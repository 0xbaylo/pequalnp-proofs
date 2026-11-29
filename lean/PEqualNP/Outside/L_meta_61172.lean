import Mathlib
import PEqualNP.Defs
import Mathlib

namespace PEqualNP.Outside.L_meta_61172

def fwStep {m : ℕ} (D : Fin m → Fin m → ℕ) (k : Fin m) : Fin m → Fin m → ℕ :=
  fun i j => min (D i j) (D i k + D k j)

lemma fwFold_le {m : ℕ} (L : List (Fin m)) (D : Fin m → Fin m → ℕ) (u v : Fin m) :
    (L.foldl fwStep D) u v ≤ D u v := by
  induction L generalizing D with
  | nil => exact le_rfl
  | cons j rest ih =>
    simp only [List.foldl_cons]
    exact le_trans (ih (fwStep D j)) (Nat.min_le_left _ _)

lemma fwStep_preserves_tri {m : ℕ} {D : Fin m → Fin m → ℕ}
    (hdiag : ∀ u, D u u = 0) (j : Fin m) :
    (∀ u, fwStep D j u u = 0) ∧
    (∀ a b, fwStep D j a b ≤ fwStep D j a j + fwStep D j j b) ∧
    (∀ i, (∀ a b, D a b ≤ D a i + D i b) → ∀ a b, fwStep D j a b ≤ fwStep D j a i + fwStep D j i b) := by
  refine ⟨?_, ?_, ?_⟩
  · intro u
    have h := hdiag u
    dsimp only [fwStep]
    omega
  · intro a b
    have hjj := hdiag j
    dsimp only [fwStep]
    omega
  · intro i hi a b
    have h1 := hi a b
    have h2 := hi a j
    have h3 := hi j b
    dsimp only [fwStep]
    omega

lemma fwFold_tri {m : ℕ} (L : List (Fin m)) (D : Fin m → Fin m → ℕ)
    (S : List (Fin m)) (hdiag : ∀ u, D u u = 0)
    (hS : ∀ i ∈ S, ∀ a b, D a b ≤ D a i + D i b) :
    ∀ i ∈ S ++ L, ∀ a b, (L.foldl fwStep D) a b ≤ (L.foldl fwStep D) a i + (L.foldl fwStep D) i b := by
  induction L generalizing D S with
  | nil => simpa using hS
  | cons j rest ih =>
    simp only [List.foldl_cons]
    obtain ⟨hdiag', hj, hpres⟩ := fwStep_preserves_tri hdiag j
    have hS' : ∀ i ∈ S ++ [j], ∀ a b, fwStep D j a b ≤ fwStep D j a i + fwStep D j i b := by
      intro i hi
      simp only [List.mem_append, List.mem_singleton] at hi
      rcases hi with hi | rfl
      · exact hpres i (hS i hi)
      · exact hj
    intro i hi a b
    have hi' : i ∈ (S ++ [j]) ++ rest := by
      simp only [List.mem_append, List.mem_cons, List.mem_singleton] at hi ⊢
      tauto
    exact ih (fwStep D j) (S ++ [j]) hdiag' hS' i hi' a b

lemma fw_tri {m : ℕ} (M : Fin m → Fin m → ℕ) (hdiag : ∀ u, M u u = 0) (u z v : Fin m) :
    ((List.finRange m).foldl fwStep M) u v ≤
      ((List.finRange m).foldl fwStep M) u z + ((List.finRange m).foldl fwStep M) z v :=
  fwFold_tri (List.finRange m) M [] hdiag (by simp) z (by simp [List.mem_finRange]) u v

lemma fwFold_inv {m : ℕ} (x : Fin m → ℤ) (N : ℕ) (L : List (Fin m)) (D : Fin m → Fin m → ℕ)
    (h : ∀ u v, N ≤ D u v ∨ x v - x u ≤ (D u v : ℤ)) :
    ∀ u v, N ≤ (L.foldl fwStep D) u v ∨ x v - x u ≤ ((L.foldl fwStep D) u v : ℤ) := by
  induction L generalizing D with
  | nil => exact h
  | cons k rest ih =>
    simp only [List.foldl_cons]
    apply ih
    intro u v
    have h1 := h u v
    have h2 := h u k
    have h3 := h k v
    dsimp only [fwStep]
    omega

lemma fwFold_sym {m : ℕ} (L : List (Fin m)) (D : Fin m → Fin m → ℕ)
    (h : ∀ u v, D u v = D v u) : ∀ u v, (L.foldl fwStep D) u v = (L.foldl fwStep D) v u := by
  induction L generalizing D with
  | nil => exact h
  | cons k rest ih =>
    simp only [List.foldl_cons]
    apply ih
    intro u v
    have h1 := h u v
    have h2 := h u k
    have h3 := h k v
    dsimp only [fwStep]
    omega

theorem comb {m : ℕ} (N : ℕ) (c : Fin m → Fin m → ℕ) (E : SimpleGraph (Fin m))
    (D F : Fin m → Fin m → ℕ) (Ext : (Fin m → ℤ) → Prop)
    (hc_sym : ∀ i j, c i j = c j i) (hcN : ∀ i j, c i j < N)
    (hD_le : ∀ i j, D i j ≤ c i j) (hD_diag : ∀ i, D i i = 0)
    (hD_tri : ∀ u z v, D u v ≤ D u z + D z v) (hD_sym : ∀ u v, D u v = D v u)
    (hD_inv : ∀ x : Fin m → ℤ, (∀ i j, x j - x i ≤ (c i j : ℤ)) → ∀ i j, x j - x i ≤ (D i j : ℤ))
    (hF_diag : ∀ i, F i i = 0) (hF_tri : ∀ u z v, F u v ≤ F u z + F z v)
    (hF_edge : ∀ a b, E.Adj a b → F a b ≤ c a b)
    (hF_inv : ∀ x : Fin m → ℤ, (∀ a b, E.Adj a b → x b - x a ≤ (c a b : ℤ)) →
      ∀ u v, N ≤ F u v ∨ x v - x u ≤ (F u v : ℤ))
    (hExt : ∀ h, Ext h ↔ ∀ i j, |h i - h j| ≤ (c i j : ℤ)) :
    ((∀ h : Fin m → ℤ, Ext h ↔ ∀ i j, E.Adj i j → |h i - h j| ≤ (c i j : ℤ)) ↔
      ((∀ i j, D i j = 0 → F i j = 0) ∧
       (∀ i j, (0 < D i j ∧ ∀ k, 0 < D i k → 0 < D k j → D i j < D i k + D k j) →
         ∃ a b, D i a = 0 ∧ D j b = 0 ∧ E.Adj a b ∧ c a b = D i j))) := by
  have hDN : ∀ i j, D i j < N := fun i j => lt_of_le_of_lt (hD_le i j) (hcN i j)

  have step1 : (∀ h : Fin m → ℤ, Ext h ↔ ∀ i j, E.Adj i j → |h i - h j| ≤ (c i j : ℤ)) ↔
      ∀ i j, F i j ≤ D i j := by
    constructor
    · intro H i0 j0
      by_contra hlt
      push_neg at hlt
      let h : Fin m → ℤ := fun k => ((min (F i0 k) N : ℕ) : ℤ)
      have hE : ∀ i j, E.Adj i j → |h i - h j| ≤ (c i j : ℤ) := by
        intro a b hab
        have t1 := hF_tri i0 a b
        have t2 := hF_tri i0 b a
        have e1 := hF_edge a b hab
        have e2 := hF_edge b a hab.symm
        have cs := hc_sym a b
        simp only [h]
        rw [abs_le]
        constructor <;> omega
      have hx := (hExt h).1 ((H h).2 hE)
      have hx' : ∀ i j, h j - h i ≤ (c i j : ℤ) := by
        intro i j
        have := hx j i
        have cs := hc_sym i j
        rw [abs_le] at this
        omega
      have := hD_inv h hx' i0 j0
      have d0 := hF_diag i0
      have dn := hDN i0 j0
      simp only [h] at this
      omega
    · intro Q h
      constructor
      · intro hx i j _
        exact (hExt h).1 hx i j
      · intro hE
        refine (hExt h).2 ?_
        have hE' : ∀ a b, E.Adj a b → h b - h a ≤ (c a b : ℤ) := by
          intro a b hab
          have := hE a b hab
          rw [abs_le] at this
          omega
        have key := hF_inv h hE'
        have one : ∀ u v, h v - h u ≤ (c u v : ℤ) := by
          intro u v
          have k1 := key u v
          have q1 := Q u v
          have l1 := hD_le u v
          have n1 := hDN u v
          omega
        intro i j
        rw [abs_le]
        have o1 := one i j
        have o2 := one j i
        have cs := hc_sym i j
        constructor <;> omega
  rw [step1]
  constructor
  · intro Q
    refine ⟨fun i j h0 => ?_, ?_⟩
    · have := Q i j
      omega
    · intro i j ⟨hpos, hprim⟩
      by_contra hno
      push_neg at hno
      let h : Fin m → ℤ := fun k => (D i k : ℤ) + (if D k j = 0 then 1 else 0)
      have hE : ∀ a b, E.Adj a b → h b - h a ≤ (c a b : ℤ) := by
        intro a b hab
        have t1 := hD_tri i a b
        have l1 := hD_le a b
        simp only [h]
        by_cases hb : D b j = 0
        · by_cases ha : D a j = 0
          · simp only [hb, ha, if_true]
            omega
          · simp only [hb, ha, if_true, if_false]
            by_contra hbad
            have e1 : D a b = c a b := by omega
            have e2 : D i b = D i a + D a b := by omega
            have t2 := hD_tri i b j
            have t3 := hD_tri i j b
            have s1 := hD_sym j b
            have t4 := hD_tri a b j
            have t5 := hD_tri i a j
            have eij : D i j = D i a + D a j := by omega
            have hia : D i a = 0 := by
              by_contra hia
              have := hprim a (by omega) (by omega)
              omega
            exact hno a b hia (by omega) hab (by omega)
        · by_cases ha : D a j = 0
          · simp only [hb, ha, if_true, if_false]
            omega
          · simp only [hb, ha, if_false]
            omega
      have key := hF_inv h hE i j
      have q := Q i j
      have dn := hDN i j
      have djj := hD_diag j
      have dii := hD_diag i
      simp only [h, djj, dii, if_true] at key
      have hne : D i j ≠ 0 := by omega
      simp only [hne, if_false] at key
      omega
  · rintro ⟨R1, R2⟩
    have main : ∀ d, ∀ i j, D i j = d → F i j ≤ D i j := by
      intro d
      induction d using Nat.strong_induction_on with
      | _ d ih =>
        intro i j hd
        by_cases h0 : D i j = 0
        · have := R1 i j h0
          omega
        · by_cases hprim : ∀ k, 0 < D i k → 0 < D k j → D i j < D i k + D k j
          · obtain ⟨a, b, ha, hb, hab, hc⟩ := R2 i j ⟨by omega, hprim⟩
            have f1 := R1 i a ha
            have f2 := R1 b j (by rw [hD_sym]; exact hb)
            have t1 := hF_tri i a j
            have t2 := hF_tri a b j
            have e := hF_edge a b hab
            omega
          · push_neg at hprim
            obtain ⟨k, hk1, hk2, hk3⟩ := hprim
            have tr := hD_tri i k j
            have i1 := ih (D i k) (by omega) i k rfl
            have i2 := ih (D k j) (by omega) k j rfl
            have t := hF_tri i k j
            omega
    exact fun i j => main _ i j rfl

lemma walk_parity {n : ℕ} {G : SimpleGraph (Fin n)} {side : Fin n → Bool}
    (hbip : ∀ x y, G.Adj x y → side x ≠ side y) {a b : Fin n} (w : G.Walk a b) :
    (w.length % 2 = 0 ↔ side a = side b) := by
  induction w with
  | nil => simp
  | @cons u v t hadj p ih =>
    rw [SimpleGraph.Walk.length_cons]
    have hs := hbip u v hadj
    revert hs ih
    generalize side u = s1
    generalize side v = s2
    generalize side t = s3
    generalize p.length = l
    intro ih hs
    cases s1 <;> cases s2 <;> cases s3 <;> simp_all <;> omega

lemma walk_lip {n : ℕ} {G : SimpleGraph (Fin n)} {H : Fin n → ℤ}
    (hH : ∀ x y, G.Adj x y → |H x - H y| = 1) {a b : Fin n} (w : G.Walk a b) :
    |H a - H b| ≤ (w.length : ℤ) := by
  induction w with
  | nil => simp
  | @cons u v t hadj p ih =>
    rw [SimpleGraph.Walk.length_cons]
    have h1 := hH u v hadj
    rw [abs_le] at ih ⊢
    rw [abs_eq (by norm_num)] at h1
    push_cast
    constructor <;> omega

lemma dist_lt {n : ℕ} {G : SimpleGraph (Fin n)} (hconn : G.Connected) (a b : Fin n) :
    G.dist a b < n := by
  obtain ⟨p, hp, hl⟩ := hconn.exists_path_of_dist a b
  have := hp.length_lt
  simp only [Fintype.card_fin] at this
  omega

lemma dist_edge {n : ℕ} {G : SimpleGraph (Fin n)} (hconn : G.Connected) (a : Fin n)
    {x y : Fin n} (hxy : G.Adj x y) : G.dist a y ≤ G.dist a x + 1 := by
  have := hconn.dist_triangle (u := a) (v := x) (w := y)
  rw [SimpleGraph.dist_eq_one_iff_adj.2 hxy] at this
  exact this

lemma dist_par {n : ℕ} {G : SimpleGraph (Fin n)} {side : Fin n → Bool} (hconn : G.Connected)
    (hbip : ∀ x y, G.Adj x y → side x ≠ side y) (a b : Fin n) :
    (G.dist a b % 2 = 0 ↔ side a = side b) := by
  obtain ⟨w, hw⟩ := hconn.exists_walk_length_eq_dist a b
  rw [← hw]
  exact walk_parity hbip w

theorem ext_char {n p : ℕ} (G : SimpleGraph (Fin n)) (side : Fin n → Bool) (tip : Fin (p+1) → Fin n)
    (hconn : G.Connected) (hbip : ∀ x y, G.Adj x y → side x ≠ side y)
    (htip : ∀ i, side (tip i) = false) (h : Fin (p+1) → ℤ) :
    (∃ H : Fin n → ℤ, (∀ x y, G.Adj x y → |H x - H y| = 1) ∧ (∀ i, H (tip i) = 6*h i)) ↔
      ∀ i j, |h i - h j| ≤ ((G.dist (tip i) (tip j) / 6 : ℕ) : ℤ) := by
  constructor
  · rintro ⟨H, hH, ht⟩ i j
    obtain ⟨w, hw⟩ := hconn.exists_walk_length_eq_dist (tip i) (tip j)
    have := walk_lip hH w
    rw [hw, ht i, ht j] at this
    rw [abs_le] at this ⊢
    generalize G.dist (tip i) (tip j) = d at this ⊢
    constructor <;> omega
  · intro hh
    let H : Fin n → ℤ := fun x => Finset.univ.inf' Finset.univ_nonempty
      (fun i => 6*h i + (G.dist (tip i) x : ℤ))
    have Hle : ∀ x i, H x ≤ 6*h i + (G.dist (tip i) x : ℤ) := fun x i =>
      Finset.inf'_le _ (Finset.mem_univ i)
    have Heq : ∀ x, ∃ i, H x = 6*h i + (G.dist (tip i) x : ℤ) := by
      intro x
      obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' (s := Finset.univ) Finset.univ_nonempty
        (fun i => 6*h i + (G.dist (tip i) x : ℤ))
      exact ⟨i, hi⟩
    refine ⟨H, ?_, ?_⟩
    · intro x y hxy
      obtain ⟨i, hi⟩ := Heq x
      obtain ⟨j, hj⟩ := Heq y
      have a1 := Hle y i
      have a2 := Hle x j
      have b1 := dist_edge hconn (tip i) hxy
      have b2 := dist_edge hconn (tip j) hxy.symm
      have p1 := dist_par hconn hbip (tip i) x
      have p2 := dist_par hconn hbip (tip j) y
      have s := hbip x y hxy
      rw [htip] at p1 p2
      rw [hi, hj]
      rw [hi] at a2
      rw [hj] at a1
      generalize G.dist (tip i) x = d1 at *
      generalize G.dist (tip j) y = d2 at *
      generalize G.dist (tip i) y = d3 at *
      generalize G.dist (tip j) x = d4 at *
      rw [abs_eq (by norm_num)]
      revert p1 p2 s
      cases side x <;> cases side y <;> simp <;> intro p1 p2 <;> omega
    · intro j
      obtain ⟨i, hi⟩ := Heq (tip j)
      have a1 := Hle (tip j) j
      rw [SimpleGraph.dist_self] at a1
      have hb := hh i j
      rw [abs_le] at hb
      rw [hi] at a1 ⊢
      generalize G.dist (tip i) (tip j) = d at *
      omega

lemma init_facts {m : ℕ} (N : ℕ) (c : Fin m → Fin m → ℕ) (E : SimpleGraph (Fin m))
    (M : Fin m → Fin m → ℕ) (hc_sym : ∀ i j, c i j = c j i)
    (h0 : ∀ i, M i i = 0) (h1 : ∀ i j, i ≠ j → E.Adj i j → M i j = c i j)
    (h2 : ∀ i j, i ≠ j → ¬E.Adj i j → M i j = N) :
    (∀ i, ((List.finRange m).foldl fwStep M) i i = 0) ∧
    (∀ u z v, ((List.finRange m).foldl fwStep M) u v ≤
      ((List.finRange m).foldl fwStep M) u z + ((List.finRange m).foldl fwStep M) z v) ∧
    (∀ u v, ((List.finRange m).foldl fwStep M) u v = ((List.finRange m).foldl fwStep M) v u) ∧
    (∀ a b, E.Adj a b → ((List.finRange m).foldl fwStep M) a b ≤ c a b) ∧
    (∀ x : Fin m → ℤ, (∀ a b, E.Adj a b → x b - x a ≤ (c a b : ℤ)) →
      ∀ u v, N ≤ ((List.finRange m).foldl fwStep M) u v ∨
        x v - x u ≤ (((List.finRange m).foldl fwStep M) u v : ℤ)) := by
  refine ⟨?_, fw_tri M h0, ?_, ?_, ?_⟩
  · intro i
    have := fwFold_le (List.finRange m) M i i
    rw [h0] at this
    omega
  · apply fwFold_sym
    intro u v
    by_cases huv : u = v
    · rw [huv]
    · by_cases ha : E.Adj u v
      · rw [h1 u v huv ha, h1 v u (Ne.symm huv) ha.symm, hc_sym]
      · rw [h2 u v huv ha, h2 v u (Ne.symm huv) (fun h => ha h.symm)]
  · intro a b hab
    have := fwFold_le (List.finRange m) M a b
    rw [h1 a b (E.ne_of_adj hab) hab] at this
    exact this
  · intro x hx
    apply fwFold_inv
    intro u v
    by_cases huv : u = v
    · right
      rw [huv, h0]
      simp
    · by_cases ha : E.Adj u v
      · right
        rw [h1 u v huv ha]
        exact hx u v ha
      · left
        rw [h2 u v huv ha]

theorem main (n p : ℕ) (G : SimpleGraph (Fin n)) (side : Fin n → Bool) (tip : Fin (p+1) → Fin n)
    (hconn : G.Connected) (hbip : ∀ x y, G.Adj x y → side x ≠ side y)
    (htip : ∀ i, side (tip i) = false)
    (E : SimpleGraph (Fin (p+1))) (M0 M1 : Fin (p+1) → Fin (p+1) → ℕ)
    (a0 : ∀ i, M0 i i = 0)
    (a1 : ∀ i j, i ≠ j → (⊤ : SimpleGraph (Fin (p+1))).Adj i j → M0 i j = G.dist (tip i) (tip j) / 6)
    (a2 : ∀ i j, i ≠ j → ¬(⊤ : SimpleGraph (Fin (p+1))).Adj i j → M0 i j = n+1)
    (b0 : ∀ i, M1 i i = 0)
    (b1 : ∀ i j, i ≠ j → E.Adj i j → M1 i j = G.dist (tip i) (tip j) / 6)
    (b2 : ∀ i j, i ≠ j → ¬E.Adj i j → M1 i j = n+1) :
    ((∀ h : Fin (p+1) → Int,
        (∃ H : Fin n → Int, (∀ x y, G.Adj x y → |H x - H y| = 1) ∧
          (∀ i, H (tip i) = 6*h i)) ↔
          ∀ i j, E.Adj i j → |h i-h j| ≤ ((G.dist (tip i) (tip j) / 6 : ℕ) : Int)) ↔
       ((∀ i j, ((List.finRange (p+1)).foldl fwStep M0) i j = 0 →
            ((List.finRange (p+1)).foldl fwStep M1) i j = 0) ∧
        (∀ i j, (0 < ((List.finRange (p+1)).foldl fwStep M0) i j ∧ ∀ k : Fin (p+1),
            0 < ((List.finRange (p+1)).foldl fwStep M0) i k →
            0 < ((List.finRange (p+1)).foldl fwStep M0) k j →
            ((List.finRange (p+1)).foldl fwStep M0) i j <
              ((List.finRange (p+1)).foldl fwStep M0) i k +
              ((List.finRange (p+1)).foldl fwStep M0) k j) → ∃ a b : Fin (p+1),
          ((List.finRange (p+1)).foldl fwStep M0) i a = 0 ∧
          ((List.finRange (p+1)).foldl fwStep M0) j b = 0 ∧ E.Adj a b ∧
          G.dist (tip a) (tip b) / 6 = ((List.finRange (p+1)).foldl fwStep M0) i j))) := by
  have hc_sym : ∀ i j, G.dist (tip i) (tip j) / 6 = G.dist (tip j) (tip i) / 6 := by
    intro i j
    rw [SimpleGraph.dist_comm]
  have hcN : ∀ i j, G.dist (tip i) (tip j) / 6 < n+1 := by
    intro i j
    have := dist_lt hconn (tip i) (tip j)
    omega
  obtain ⟨d0, dtri, dsym, dedge, dinv⟩ := init_facts (n+1) _ ⊤ M0 hc_sym a0 a1 a2
  obtain ⟨f0, ftri, fsym, fedge, finv⟩ := init_facts (n+1) _ E M1 hc_sym b0 b1 b2
  have dle : ∀ i j, ((List.finRange (p+1)).foldl fwStep M0) i j ≤ G.dist (tip i) (tip j) / 6 := by
    intro i j
    by_cases hij : i = j
    · rw [hij, d0]
      omega
    · exact dedge i j ((SimpleGraph.top_adj i j).2 hij)
  refine comb (n+1) (fun i j => G.dist (tip i) (tip j) / 6) E _ _ _ hc_sym hcN dle d0 dtri dsym
    ?_ f0 ftri fedge finv (fun h => ext_char G side tip hconn hbip htip h)
  intro x hx i j
  have := dinv x (fun a b _ => hx a b) i j
  have l := dle i j
  have l2 := hcN i j
  omega

end PEqualNP.Outside.L_meta_61172

theorem PEqualNP.Outside.L_meta_61172 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ n p : Nat,
  let V := Fin n
  let P := Fin (p+1)
  ∀ (G : SimpleGraph V) (side : V → Bool) (tip : P → V),
    G.Connected → (∀ x y, G.Adj x y → side x ≠ side y) →
    (∀ i, side (tip i) = false) →
    let cost := fun i j : P => G.dist (tip i) (tip j) / 6
    let close := fun (E : SimpleGraph P) =>
      (List.finRange (p+1)).foldl
        (fun (D : P → P → Nat) k => fun i j => min (D i j) (D i k + D k j))
        (fun i j => if i = j then 0 else if E.Adj i j then cost i j else n+1)
    let D := close ⊤
    let primitive := fun i j : P => 0 < D i j ∧ ∀ k : P,
      0 < D i k → 0 < D k j → D i j < D i k + D k j
    ∀ E : SimpleGraph P,
      ((∀ h : P → Int,
        (∃ H : V → Int, (∀ x y, G.Adj x y → |H x - H y| = 1) ∧
          (∀ i, H (tip i) = 6*h i)) ↔
          ∀ i j, E.Adj i j → |h i-h j| ≤ (cost i j : Int)) ↔
       ((∀ i j, D i j = 0 → close E i j = 0) ∧
        (∀ i j, primitive i j → ∃ a b : P,
          D i a = 0 ∧ D j b = 0 ∧ E.Adj a b ∧ cost a b = D i j)))) := by
  intro n p V P G side tip hconn hbip htip cost close D primitive E
  exact PEqualNP.Outside.L_meta_61172.main n p G side tip hconn hbip htip E _ _
    (fun i => if_pos rfl) (fun i j h1 h2 => (if_neg h1).trans (if_pos h2))
    (fun i j h1 h2 => (if_neg h1).trans (if_neg h2))
    (fun i => if_pos rfl) (fun i j h1 h2 => (if_neg h1).trans (if_pos h2))
    (fun i j h1 h2 => (if_neg h1).trans (if_neg h2))
