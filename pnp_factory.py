#!/usr/bin/env python3
"""pnp_factory: boucle d'usine autour de tools/pnp.sh pour open-goat/pequalnp-proofs.

Une instance = un clone du fork = une place au desk. Lancer depuis la racine du clone :

    python3 pnp_factory.py                # boucle : next -> preuve -> check -> submit
    python3 pnp_factory.py --dry-unit L-meta-123   # ne parle pas au desk : regenere le fichier d'une unit deja prise
    python3 pnp_factory.py --selftest     # teste le generateur sans desk ni Lean

Famille traitee sans modele : "il existe un circuit FanInTwo de taille <= N qui calcule ce masque"
(le fichier fait ~1,3 Ko, preuve par `decide +kernel`).
Toute autre famille : selon --unknown, l'unit est rendue (release) ou gardee pour une session avec modele.
Rien n'est envoye si `tools/pnp.sh check` ne passe pas.
"""
import argparse, csv, json, os, random, re, subprocess, sys, time

PNP = ["tools/pnp.sh"]
NUM = r"(\d+)"
CIRC_RE = re.compile(
    r"^\(?\s*∃ C : PEqualNP\.CircuitLowerBounds\.Circuit, PEqualNP\.MetaComplexity\.FanInTwo C ∧ C\.size ≤ " + NUM +
    r" ∧ ∀ i j : Fin " + NUM + r", C\.eval \(List\.ofFn fun k : Fin " + NUM + r" => decide \(k = i ∨ k = j\)\) = \(" + NUM +
    r" : ℕ\)\.testBit \(" + NUM + r" \* min i\.val j\.val \+ max i\.val j\.val\)\s*\)?$")


# ---------------------------------------------------------------- la famille "circuit existe"
def parse_circuit_statement(st):
    """-> (n, size, mask) ou None. Refuse tout enonce qui n'a pas exactement la forme connue."""
    m = CIRC_RE.match(re.sub(r"\s+", " ", st.strip()))
    if not m: return None
    size, n1, n2, mask, n3 = (int(x) for x in m.groups())
    if not (n1 == n2 == n3 and 1 <= n1 <= 12 and size <= 64): return None
    return n1, size, mask


def spec_points(n, mask):
    """Les entrees que l'enonce contraint : un ou deux bits a 1. -> [(liste de bits, valeur attendue)]"""
    pts = []
    for i in range(n):
        for j in range(i, n):
            pts.append(([k == i or k == j for k in range(n)], bool((mask >> (n * i + j)) & 1)))
    return pts


def lean_eval(gates, output, x):
    """Circuit.eval de PEqualNP.Defs.CircuitLowerBounds, a l'identique (fil absent = false)."""
    w = list(x)
    get = lambda i: w[i] if 0 <= i < len(w) else False
    for op, ins in gates:
        v = [get(i) for i in ins]
        if op == "and": r = all(v)
        elif op == "or": r = any(v)
        elif op == "not": r = not (v[0] if v else False)
        else: raise ValueError(op)
        w.append(r)
    return get(output)


def circuit_ok(gates, output, n, size, mask):
    if len(gates) > size: return False
    if any(op not in ("and", "or", "not") or len(ins) > 2 for op, ins in gates): return False
    return all(lean_eval(gates, output, x) == want for x, want in spec_points(n, mask))


GATE_RES = [re.compile(r"(?i)\b(and|or|not)\b[^0-9A-Za-z]{0,12}(\d+)(?:[^0-9A-Za-z]{1,6}(\d+))?"),
            re.compile(r"(?i)\b(and|or|not)\b[^0-9\n]{0,40}?\[\s*(\d+)(?:\s*,\s*(\d+))?\s*\]"),
            re.compile(r"(?i)\b(and|or|not)\b[^0-9\n]{0,40}?(\d+)(?:\s*[,; ]\s*(\d+))?")]


def gates_from_text(text, n, size, mask):
    """Cherche une liste de portes dans un texte libre (le SKETCH du desk). Tolerant sur la notation, strict sur le
    resultat : on ne rend un circuit que s'il satisfait l'enonce, recalcule ici."""
    if not text: return None
    for rx in GATE_RES:
        found = [(m.group(1).lower(), [int(m.group(2))] + ([int(m.group(3))] if m.group(3) else [])) for m in rx.finditer(text)]
        if not found: continue
        for gates in (found, found[:size]):
            gates = [(op, ins[:1] if op == "not" else ins) for op, ins in gates]
            outs = [int(x) for x in re.findall(r"(?i)out(?:put)?[^0-9]{0,12}(\d+)", text)] + [n + len(gates) - 1] + list(range(n + len(gates)))
            for o in outs:
                if circuit_ok(gates, o, n, size, mask): return gates, o
    return None


C_SRC = r"""
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <time.h>
#include <math.h>
typedef unsigned __int128 V;
static uint64_t s0, s1;
static inline uint64_t rnd(void){uint64_t x=s0,y=s1;s0=y;x^=x<<23;s1=x^y^(x>>17)^(y>>26);return s1+y;}
static inline int pc(V v){return __builtin_popcountll((uint64_t)v)+__builtin_popcountll((uint64_t)(v>>64));}
static V hex(const char*s){V v=0;for(;*s;s++){int d=(*s>='a')?*s-'a'+10:*s-'0';v=(v<<4)|d;}return v;}
int main(int c,char**a){
  int n=atoi(a[1]),size=atoi(a[2]);double budget=atof(a[3]);s0=strtoull(a[4],0,10)*2654435761u+1;s1=88172645463325252ull;
  V full=hex(a[5]),target=hex(a[6]),w[160];int op[128],x[128],y[128],bo[128],bx[128],by[128];
  for(int k=0;k<n;k++)w[k]=hex(a[7+k]);
  time_t end=time(0)+(time_t)budget;
  while(time(0)<end){
    for(int p=0;p<size;p++){op[p]=rnd()%3;x[p]=rnd()%(n+p);y[p]=rnd()%(n+p);}
    int cost=1000,out=0;double T=1.5;
    for(long step=0;step<4000000;step++){
      int p=-1,oo=0,ox=0,oy=0;
      if(step){p=rnd()%size;oo=op[p];ox=x[p];oy=y[p];int r=rnd()%3;
        if(r==0)op[p]=rnd()%3;else if(r==1)x[p]=rnd()%(n+p);else y[p]=rnd()%(n+p);}
      int best=1000,bw=0;
      for(int g=0;g<size;g++){V v=op[g]==0?(w[x[g]]&w[y[g]]):op[g]==1?(w[x[g]]|w[y[g]]):(~w[x[g]]&full);w[n+g]=v;
        int d=pc(v^target);if(d<best){best=d;bw=n+g;}}
      if(p<0||best<=cost||(double)(rnd()%1000000)/1e6<exp((cost-best)/T)){cost=best;out=bw;}
      else{op[p]=oo;x[p]=ox;y[p]=oy;}
      if(cost==0)break;
      T*=0.999998;if(T<0.12)T=0.12;
      if((step&65535)==0&&time(0)>=end)break;
    }
    if(cost==0){
      for(int g=0;g<size;g++){V v=op[g]==0?(w[x[g]]&w[y[g]]):op[g]==1?(w[x[g]]|w[y[g]]):(~w[x[g]]&full);w[n+g]=v;}
      for(int g=0;g<size;g++)printf("%s %d %d\n",op[g]==0?"and":op[g]==1?"or":"not",x[g],y[g]);
      printf("out %d\n",out);return 0;}
  }
  return 1;}
"""


def c_search(n, size, full, target, inp, budget_s, seed):
    """La meme recherche, compilee (environ mille fois plus rapide). -> lignes de sortie, ou None si pas de compilateur."""
    d = os.path.join(os.path.expanduser("~"), ".cache", "pnp_factory"); exe = os.path.join(d, "sa3")
    try:
        if not os.path.exists(exe):
            os.makedirs(d, exist_ok=True); src = os.path.join(d, "sa3.c"); open(src, "w").write(C_SRC)
            if subprocess.run(["cc", "-O2", "-o", exe, src, "-lm"], capture_output=True).returncode != 0: return None
        p = subprocess.run([exe, str(n), str(size), str(budget_s), str(seed or random.randrange(1, 10**9)), "%x" % full, "%x" % target] + ["%x" % v for v in inp],
                           capture_output=True, text=True, timeout=budget_s + 30)
        return p.stdout.splitlines() if p.returncode == 0 else []
    except Exception:
        return None


def search_circuit(n, size, mask, budget_s=45.0, seed=None):
    """Recherche locale d'un circuit de taille <= size correct sur les points de l'enonce. -> (gates, output) ou None."""
    rng = random.Random(seed)
    pts = spec_points(n, mask); P = len(pts); full = (1 << P) - 1
    target = sum(1 << p for p, (_, want) in enumerate(pts) if want)
    inp = [sum(1 << p for p, (x, _) in enumerate(pts) if x[k]) for k in range(n)]
    for k in range(n):                       # taille 0 : une entree suffit
        if inp[k] == target: return [], k
    if target == 0: return [], n             # fil absent = false
    if size == 0: return None
    if P <= 128 and size <= 120:
        lines = c_search(n, size, full, target, inp, int(budget_s), seed)
        if lines is not None:
            if not lines: return None
            gates = [(l.split()[0], [int(l.split()[1])] if l.split()[0] == "not" else [int(l.split()[1]), int(l.split()[2])]) for l in lines if not l.startswith("out")]
            out = int([l for l in lines if l.startswith("out")][0].split()[1])
            gates, out = prune(gates, out, n)
            return (gates, out) if circuit_ok(gates, out, n, size, mask) else None
    OPS = ("and", "or", "not")

    def run(g):
        w = inp[:]
        for op, a, b in g:
            w.append((w[a] & w[b]) if op == "and" else (w[a] | w[b]) if op == "or" else (~w[a] & full))
        best, bw = P + 1, 0
        for idx in range(n, len(w)):
            d = bin(w[idx] ^ target).count("1")
            if d < best: best, bw = d, idx
        return best, bw

    def rand_gate(pos): return (rng.choice(OPS), rng.randrange(n + pos), rng.randrange(n + pos))

    end = time.time() + budget_s
    while time.time() < end:
        g = [rand_gate(p) for p in range(size)]
        cost, out = run(g); T = 1.2
        for step in range(60000):
            if cost == 0: break
            p = rng.randrange(size); old = g[p]; r = rng.random()
            if r < 0.34: g[p] = (rng.choice(OPS), old[1], old[2])
            elif r < 0.67: g[p] = (old[0], rng.randrange(n + p), old[2])
            else: g[p] = (old[0], old[1], rng.randrange(n + p))
            c2, o2 = run(g)
            if c2 <= cost or rng.random() < pow(2.718281828, (cost - c2) / T): cost, out = c2, o2
            else: g[p] = old
            T = max(0.15, T * 0.99985)
            if step % 2000 == 0 and time.time() > end: break
        if cost == 0:
            gates = [(op, [a] if op == "not" else [a, b]) for op, a, b in g]
            gates, out = prune(gates, out, n)
            if circuit_ok(gates, out, n, size, mask): return gates, out
    return None


def prune(gates, out, n):
    """Retire les portes dont la sortie ne sert pas, et renumerote."""
    need, keep = {out}, []
    for idx in range(len(gates) - 1, -1, -1):
        if n + idx in need:
            keep.append(idx); need.update(gates[idx][1])
    keep.sort(); new = {i: i for i in range(n)}
    for pos, idx in enumerate(keep): new[n + idx] = n + pos
    return [(gates[i][0], [new[a] for a in gates[i][1]]) for i in keep], new.get(out, out)


def render_circuit_file(skeleton, module, gates, output):
    """Garde les imports et l'enonce du squelette ecrit par pnp.sh, tels quels ; ajoute le circuit et la preuve."""
    head, sep, _ = skeleton.rpartition(":= by\n  sorry")
    if not sep: raise ValueError("squelette inattendu : `:= by / sorry` introuvable")
    cut = head.rfind("\ntheorem " + module)
    if cut < 0: raise ValueError("squelette inattendu : theoreme introuvable")
    imports, thm = head[:cut + 1], head[cut + 1:]
    if "import PEqualNP.Defs" not in imports: imports = imports.rstrip("\n") + "\nimport PEqualNP.Defs\n"
    glist = ",\n".join("      ⟨GateOp.%s, [%s]⟩" % (op, ", ".join(str(i) for i in ins)) for op, ins in gates)
    if gates:
        fan = ("  intro g hg\n  simp only [ckt, List.mem_cons, List.not_mem_nil, or_false] at hg\n  rcases hg with "
               + " | ".join(["rfl"] * len(gates)) + " <;> exact ⟨by simp, by decide⟩\n")
        body = "def ckt : Circuit :=\n  { gates := [\n%s\n    ],\n    output := %d }\n" % (glist, output)
    else:
        fan = "  intro g hg\n  simp [ckt] at hg\n"
        body = "def ckt : Circuit :=\n  { gates := [],\n    output := %d }\n" % output
    return (imports.rstrip("\n") + "\n\nnamespace " + module + "\n\nopen PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity\n\n"
            + body + "\ntheorem fan : FanInTwo ckt := by\n" + fan + "\nend " + module + "\n\n"
            + thm + ":=\n  ⟨%s.ckt, %s.fan, by decide, by decide +kernel⟩\n" % (module, module))


def solve_circuit(g, skeleton, budget):
    spec = parse_circuit_statement(g.get("statement") or "")
    if not spec: return None
    n, size, mask = spec
    hit = None
    for key in ("sketch", "context", "unlocks"):
        hit = gates_from_text(g.get(key) or "", n, size, mask)
        if hit: how = "sketch"; break
    if not hit:
        hit = search_circuit(n, size, mask, budget); how = "search"
    if not hit: return ("stuck", "aucun circuit de taille <= %d trouve en %ds" % (size, budget))
    gates, out = hit
    return ("ok", render_circuit_file(skeleton, g["module"], gates, out), how)


# ---------------------------------------------------------------- la boucle
def sh(args, timeout=None):
    p = subprocess.run(args, capture_output=True, text=True, timeout=timeout)
    return p.returncode, p.stdout, p.stderr


def log_row(path, row):
    new = not os.path.exists(path)
    with open(path, "a", newline="", encoding="utf-8") as f:
        w = csv.writer(f)
        if new: w.writerow(["time", "unit", "level", "kind", "points", "race", "family", "how", "result", "seconds", "note"])
        w.writerow(row)


def one_unit(a, gid, t0):
    st = json.load(open(os.path.join(".pnp", gid + ".json"), encoding="utf-8"))
    g, terms = st.get("gap") or {}, (st.get("lease") or {}).get("terms") or {}
    meta = [terms.get("level", ""), terms.get("kind", ""), terms.get("points", ""), int(bool(terms.get("race")))]
    done = lambda fam, how, res, note="": log_row(a.log, [time.strftime("%Y-%m-%dT%H:%M:%S"), gid] + meta + [fam, how, res, round(time.time() - t0), note]) or res
    def release(reason):
        if not a.dry_unit: sh(PNP + ["release", gid, reason], 60)
    if terms.get("race") and a.skip_race:
        release("other"); return done("?", "", "released", "course avec un autre detenteur")
    path = g.get("file")
    if not path or not os.path.exists(path):
        if a.unknown == "release": release("other")
        return done(g.get("kind", "?"), "", "skipped", "pas de fichier (unit value ou autre)")
    res = solve_circuit(g, open(path, encoding="utf-8").read(), a.budget)
    if res is None:
        if a.unknown == "release": release("other"); return done("unknown", "", "released", (g.get("statement") or "")[:80])
        return done("unknown", "", "kept", "a traiter par une session avec modele")
    if res[0] == "stuck":
        release("out_of_time"); return done("circuit", "search", "released", res[1])
    open(path, "w", encoding="utf-8", newline="\n").write(res[1])
    if a.dry_unit: print("ecrit :", path); return done("circuit", res[2], "written")
    rc, out, err = sh(PNP + ["check", gid], 1800)
    if rc != 0:
        release("does_not_elaborate"); return done("circuit", res[2], "check_failed", (err or out)[-300:].replace("\n", " "))
    if time.time() - t0 > 240: sh(PNP + ["beat", gid], 60)
    rc, out, err = sh(PNP + ["submit", gid], 600)
    if rc != 0: return done("circuit", res[2], "submit_failed", (err or out)[-300:].replace("\n", " "))
    return done("circuit", res[2], "submitted")


def loop(a):
    fails = 0; count = 0
    while a.max == 0 or count < a.max:
        if os.path.exists("STOP_FACTORY"): print("STOP_FACTORY present : arret."); return
        t0 = time.time()
        rc, out, err = sh(PNP + ["next", "--another"] + a.next_args, 120)
        m = re.search(r"^(?:UNIT|VALUE UNIT)?\s*UNIT\s+(L-[a-z]+-\d+)", out, re.M)
        if rc == 3: print("STOP du projet :", err.strip()); return
        if not m:
            w = re.search(r"ask again in about (\d+) seconds", out)
            wait = min(int(w.group(1)), 900) if w else min(30 * (fails + 1), 600)
            fails += 1; print("pas d'unit (%s) ; attente %ds" % ((out + err).strip()[-160:].replace("\n", " "), wait))
            if fails > 40: print("trop d'echecs de suite : arret."); return
            time.sleep(wait); continue
        fails = 0; count += 1
        try: res = one_unit(a, m.group(1), t0)
        except Exception as e:
            res = "error"; log_row(a.log, [time.strftime("%Y-%m-%dT%H:%M:%S"), m.group(1), "", "", "", "", "?", "", "error", round(time.time() - t0), repr(e)[:300]])
        print("%s  %s  %ds" % (m.group(1), res, time.time() - t0)); sys.stdout.flush()
        time.sleep(a.pause)


def selftest():
    n, size, mask = 5, 7, 266441
    st = "∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 7 ∧ ∀ i j : Fin 5, C.eval (List.ofFn fun k : Fin 5 => decide (k = i ∨ k = j)) = (266441 : ℕ).testBit (5 * min i.val j.val + max i.val j.val)"
    assert parse_circuit_statement(st) == (n, size, mask) and parse_circuit_statement("(" + st + ")") == (n, size, mask)
    known = [("or", [1, 2]), ("and", [0, 5]), ("or", [1, 2]), ("and", [3, 7]), ("or", [4, 6]), ("or", [9, 8]), ("not", [10])]
    assert circuit_ok(known, 11, n, size, mask)
    sk = "gates: or(1,2) and(0,5) or(1,2) and(3,7) or(4,6) or(9,8) not(10); output 11"
    assert gates_from_text(sk, n, size, mask) == (known, 11)
    hit = search_circuit(n, size, mask, 60, seed=1); assert hit and circuit_ok(hit[0], hit[1], n, size, mask)
    mod = "PEqualNP.Outside.L_meta_1"; skel = "import Mathlib\nimport PEqualNP.Defs\n\ntheorem %s : (%s) := by\n  sorry\n" % (mod, st)
    txt = render_circuit_file(skel, mod, hit[0], hit[1]); assert "sorry" not in txt and txt.count("theorem " + mod + " : (" + st + ")") == 1
    print(txt); print("selftest OK")


if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("--unknown", choices=["release", "keep"], default="release", help="famille inconnue : rendre l'unit, ou la garder pour une session avec modele")
    ap.add_argument("--budget", type=int, default=60, help="secondes de recherche de circuit quand le sketch n'en donne pas")
    ap.add_argument("--max", type=int, default=0, help="nombre d'units a prendre (0 = sans fin)")
    ap.add_argument("--pause", type=float, default=4.0, help="secondes entre deux units (le desk limite le rythme)")
    ap.add_argument("--log", default="factory_log.csv")
    ap.add_argument("--skip-race", action="store_true", help="rendre les units marquees 'racing another holder'")
    ap.add_argument("--dry-unit", help="ne parle pas au desk : regenere le fichier de cette unit deja prise")
    ap.add_argument("--selftest", action="store_true")
    a, rest = ap.parse_known_args(); a.next_args = rest
    if a.selftest: selftest(); sys.exit(0)
    if not os.path.exists("tools/pnp.sh"): sys.exit("a lancer depuis la racine du clone (tools/pnp.sh introuvable)")
    if a.dry_unit: print(one_unit(a, a.dry_unit, time.time())); sys.exit(0)
    loop(a)
