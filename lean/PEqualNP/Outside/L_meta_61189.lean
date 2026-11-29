import Mathlib
import PEqualNP.Defs
import Mathlib


namespace PEqualNP.Outside.L_meta_61189

def med (a b d : Nat) : Nat := max (min a b) (min (max a b) d)

def maj (a b d : Bool) : Bool := (a && b) || (a && d) || (b && d)

def wmF {k : Nat} (x y z : Fin k → Bool) : Fin k → Bool := fun i => maj (x i) (y i) (z i)

def smF {c : Nat} (a b d : Fin c → Nat) : Fin c → Nat := fun j => med (a j) (b j) (d j)

def LEt {c k : Nat} (ax : Fin k → Option (Fin c)) (fl : Fin k → Bool) (j : Fin c)
    (u v : Fin k → Bool) : Prop :=
  ∀ i, ax i = some j → (xor (u i) (fl i)).toNat ≤ (xor (v i) (fl i)).toNat

def LEb {c k : Nat} (ax : Fin k → Option (Fin c)) (fl : Fin k → Bool) (j : Fin c)
    (u v : Fin k → Bool) : Prop :=
  ∀ i, ax i = some j → xor (u i) (fl i) = true → xor (v i) (fl i) = true

def cnt {c k : Nat} (ax : Fin k → Option (Fin c)) (fl : Fin k → Bool) (j : Fin c)
    (w : Fin k → Bool) : Nat :=
  (Finset.univ.filter fun i => ax i = some j ∧ xor (w i) (fl i) = true).card

def dec {c k : Nat} (ax : Fin k → Option (Fin c)) (bs : Fin k → Bool) (th : Fin k → Nat)
    (s : Fin c → Nat) (i : Fin k) : Bool :=
  (ax i).elim (bs i) (fun j => xor (bs i) (decide (th i ≤ s j)))

theorem toNat_le_iff (a b : Bool) : a.toNat ≤ b.toNat ↔ (a = true → b = true) := by
  cases a <;> cases b <;> decide

theorem LEt_iff {c k : Nat} (ax : Fin k → Option (Fin c)) (fl : Fin k → Bool) (j : Fin c)
    (u v : Fin k → Bool) : LEt ax fl j u v ↔ LEb ax fl j u v := by
  unfold LEt LEb
  simp only [toNat_le_iff]

theorem cnt_le_k {c k : Nat} (ax : Fin k → Option (Fin c)) (fl : Fin k → Bool) (j : Fin c)
    (w : Fin k → Bool) : cnt ax fl j w ≤ k := by
  unfold cnt
  calc _ ≤ (Finset.univ : Finset (Fin k)).card := Finset.card_filter_le _ _
    _ = k := by simp

theorem cnt_mono {c k : Nat} (ax : Fin k → Option (Fin c)) (fl : Fin k → Bool) (j : Fin c)
    (u v : Fin k → Bool) (h : LEb ax fl j u v) : cnt ax fl j u ≤ cnt ax fl j v := by
  unfold cnt
  apply Finset.card_le_card
  intro i hi
  rw [Finset.mem_filter] at hi ⊢
  exact ⟨hi.1, hi.2.1, h i hi.2.1 hi.2.2⟩

theorem cnt_strict {c k : Nat} (ax : Fin k → Option (Fin c)) (fl : Fin k → Bool) (j : Fin c)
    (u v : Fin k → Bool) (h : LEb ax fl j v u) (hn : ¬ LEb ax fl j u v) :
    cnt ax fl j v < cnt ax fl j u := by
  unfold LEb at hn
  push_neg at hn
  obtain ⟨i, hi1, hi2, hi3⟩ := hn
  unfold cnt
  apply Finset.card_lt_card
  refine ⟨?_, ?_⟩
  · intro i' hi'
    rw [Finset.mem_filter] at hi' ⊢
    exact ⟨hi'.1, hi'.2.1, h i' hi'.2.1 hi'.2.2⟩
  · intro hsub
    have hm : i ∈ (Finset.univ.filter fun i => ax i = some j ∧ xor (u i) (fl i) = true) := by
      rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, hi1, hi2⟩
    have := hsub hm
    rw [Finset.mem_filter] at this
    exact hi3 this.2.2

theorem med_eq_mid (p q r : Nat) (h1 : p ≤ q) (h2 : q ≤ r) : med p q r = q := by
  unfold med; omega

theorem med_comm12 (p q r : Nat) : med p q r = med q p r := by unfold med; omega
theorem med_comm23 (p q r : Nat) : med p q r = med p r q := by unfold med; omega
theorem med_comm13 (p q r : Nat) : med p q r = med r q p := by unfold med; omega

theorem mid_bit (p q r f : Bool) (h1 : xor p f = true → xor q f = true)
    (h2 : xor q f = true → xor r f = true) : xor (maj p q r) f = xor q f := by
  revert h1 h2; cases p <;> cases q <;> cases r <;> cases f <;> decide

theorem cnt_mid {c k : Nat} (ax : Fin k → Option (Fin c)) (fl : Fin k → Bool) (j : Fin c)
    (a b d w : Fin k → Bool) (hab : LEb ax fl j a b) (hbd : LEb ax fl j b d)
    (hw : ∀ i, w i = maj (a i) (b i) (d i)) : cnt ax fl j w = cnt ax fl j b := by
  unfold cnt
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hi, h⟩
    refine ⟨hi, ?_⟩
    rw [hw i, mid_bit _ _ _ _ (hab i hi) (hbd i hi)] at h
    exact h
  · rintro ⟨hi, h⟩
    refine ⟨hi, ?_⟩
    rw [hw i, mid_bit _ _ _ _ (hab i hi) (hbd i hi)]
    exact h

section Rep

variable {c k : Nat} (T : (Fin k → Bool) → Prop) (ax : Fin k → Option (Fin c)) (fl : Fin k → Bool)

theorem cnt_rev
    (hchain : ∀ j x y, T x → T y → LEt ax fl j x y ∨ LEt ax fl j y x)
    (j : Fin c) (x y : Fin k → Bool) (hx : T x) (hy : T y)
    (h : cnt ax fl j x ≤ cnt ax fl j y) : LEb ax fl j x y := by
  by_contra hn
  rcases hchain j x y hx hy with h1 | h1
  · exact hn ((LEt_iff _ _ _ _ _).1 h1)
  · have := cnt_strict ax fl j x y ((LEt_iff _ _ _ _ _).1 h1) hn
    omega

theorem cnt_med
    (hchain : ∀ j x y, T x → T y → LEt ax fl j x y ∨ LEt ax fl j y x)
    (x y z : Fin k → Bool) (hx : T x) (hy : T y) (hz : T z) (j : Fin c) :
    cnt ax fl j (wmF x y z) = med (cnt ax fl j x) (cnt ax fl j y) (cnt ax fl j z) := by
  have tot : ∀ u v, T u → T v → LEb ax fl j u v ∨ LEb ax fl j v u := by
    intro u v hu hv
    rcases hchain j u v hu hv with h | h
    · exact Or.inl ((LEt_iff _ _ _ _ _).1 h)
    · exact Or.inr ((LEt_iff _ _ _ _ _).1 h)
  have mo := cnt_mono ax fl j
  rcases tot x y hx hy with hxy | hyx <;> rcases tot y z hy hz with hyz | hzy <;>
    rcases tot x z hx hz with hxz | hzx
  all_goals first
    | (rw [cnt_mid ax fl j x y z (wmF x y z) hxy hyz (fun i => rfl)]
       rw [med_eq_mid _ _ _ (mo _ _ hxy) (mo _ _ hyz)])
    | (rw [cnt_mid ax fl j x z y (wmF x y z) hxz hzy (fun i => by unfold wmF maj; cases x i <;> cases y i <;> cases z i <;> rfl)]
       rw [med_comm23, med_eq_mid _ _ _ (mo _ _ hxz) (mo _ _ hzy)])
    | (rw [cnt_mid ax fl j z x y (wmF x y z) hzx hxy (fun i => by unfold wmF maj; cases x i <;> cases y i <;> cases z i <;> rfl)]
       rw [med_comm23, med_comm12, med_eq_mid _ _ _ (mo _ _ hzx) (mo _ _ hxy)])
    | (rw [cnt_mid ax fl j y x z (wmF x y z) hyx hxz (fun i => by unfold wmF maj; cases x i <;> cases y i <;> cases z i <;> rfl)]
       rw [med_comm12, med_eq_mid _ _ _ (mo _ _ hyx) (mo _ _ hxz)])
    | (rw [cnt_mid ax fl j y z x (wmF x y z) hyz hzx (fun i => by unfold wmF maj; cases x i <;> cases y i <;> cases z i <;> rfl)]
       rw [med_comm13, med_comm12, med_eq_mid _ _ _ (mo _ _ hyz) (mo _ _ hzx)])
    | (rw [cnt_mid ax fl j z y x (wmF x y z) hzy hyx (fun i => by unfold wmF maj; cases x i <;> cases y i <;> cases z i <;> rfl)]
       rw [med_comm13, med_eq_mid _ _ _ (mo _ _ hzy) (mo _ _ hyx)])

end Rep

end PEqualNP.Outside.L_meta_61189

namespace PEqualNP.Outside.L_meta_61189

section Rep2

variable {c k : Nat} (T : (Fin k → Bool) → Prop) (ax : Fin k → Option (Fin c)) (fl : Fin k → Bool)

theorem helly
    (hchain : ∀ j x y, T x → T y → LEt ax fl j x y ∨ LEt ax fl j y x)
    (hTm : ∀ x y z, T x → T y → T z → T (wmF x y z))
    (x0 : Fin k → Bool) (hx0 : T x0)
    (s : Fin c → Nat) (hs : ∀ u v, ∃ w, T w ∧ cnt ax fl u w = s u ∧ cnt ax fl v w = s v) :
    ∃ w, T w ∧ ∀ j, cnt ax fl j w = s j := by
  have claim : ∀ J : Finset (Fin c), ∀ u v, ∃ w, T w ∧ (∀ j ∈ J, cnt ax fl j w = s j) ∧
      cnt ax fl u w = s u ∧ cnt ax fl v w = s v := by
    intro J
    induction J using Finset.induction_on with
    | empty =>
      intro u v
      obtain ⟨w, hw, h1, h2⟩ := hs u v
      exact ⟨w, hw, fun j hj => absurd hj (Finset.notMem_empty j), h1, h2⟩
    | insert a J _ ih =>
      intro u v
      obtain ⟨w1, hw1, hJ1, ha1, hu1⟩ := ih a u
      obtain ⟨w2, hw2, hJ2, ha2, hv2⟩ := ih a v
      obtain ⟨w3, hw3, hJ3, hu3, hv3⟩ := ih u v
      have hm := cnt_med T ax fl hchain w1 w2 w3 hw1 hw2 hw3
      refine ⟨wmF w1 w2 w3, hTm _ _ _ hw1 hw2 hw3, ?_, ?_, ?_⟩
      · intro j hj
        rw [Finset.mem_insert] at hj
        rw [hm j]
        rcases hj with hj | hj
        · subst hj; unfold med; omega
        · have := hJ1 j hj; have := hJ2 j hj; have := hJ3 j hj; unfold med; omega
      · rw [hm u]; unfold med; omega
      · rw [hm v]; unfold med; omega
  by_cases hc : c = 0
  · subst hc
    exact ⟨x0, hx0, fun j => j.elim0⟩
  · obtain ⟨w, hw, hJ, _, _⟩ := claim Finset.univ ⟨0, by omega⟩ ⟨0, by omega⟩
    exact ⟨w, hw, fun j => hJ j (Finset.mem_univ j)⟩

theorem thresholds
    (hchain : ∀ j x y, T x → T y → LEt ax fl j x y ∨ LEt ax fl j y x)
    (hconst : ∀ i, ax i = none → ∀ x y, T x → T y → x i = y i)
    (x0 : Fin k → Bool) (hx0 : T x0) :
    ∃ (bs : Fin k → Bool) (th : Fin k → Nat), ∀ w, T w → ∀ i,
      w i = dec ax bs th (fun j => cnt ax fl j w) i := by
  have h : ∀ i, ∃ (b : Bool) (t : Nat), ∀ w, T w →
      w i = (ax i).elim b (fun j => xor b (decide (t ≤ cnt ax fl j w))) := by
    intro i
    cases hi : ax i with
    | none =>
      exact ⟨x0 i, 0, fun w hw => by simp only [Option.elim]; exact hconst i hi w x0 hw hx0⟩
    | some j =>
      classical
      have hex : ∃ n, n = k + 1 ∨ ∃ w, T w ∧ xor (w i) (fl i) = true ∧ cnt ax fl j w = n :=
        ⟨k + 1, Or.inl rfl⟩
      refine ⟨fl i, Nat.find hex, fun w hw => ?_⟩
      simp only [Option.elim]
      have key : xor (w i) (fl i) = true ↔ Nat.find hex ≤ cnt ax fl j w := by
        constructor
        · intro hb
          exact Nat.find_min' hex (Or.inr ⟨w, hw, hb, rfl⟩)
        · intro hle
          rcases Nat.find_spec hex with h1 | ⟨w', hw', hb', hc'⟩
          · have := cnt_le_k ax fl j w; omega
          · have := cnt_rev T ax fl hchain j w' w hw' hw (by omega)
            exact this i hi hb'
      generalize Nat.find hex = t at key ⊢
      generalize cnt ax fl j w = n at key ⊢
      revert key
      cases w i <;> cases fl i <;> by_cases hh : t ≤ n <;> simp [hh]
  choose bs th hbt using h
  exact ⟨bs, th, fun w hw i => hbt i w hw⟩

end Rep2

theorem thr_med (t a b d : Nat) :
    decide (t ≤ med a b d) = maj (decide (t ≤ a)) (decide (t ≤ b)) (decide (t ≤ d)) := by
  unfold med maj
  by_cases h1 : t ≤ a <;> by_cases h2 : t ≤ b <;> by_cases h3 : t ≤ d <;>
    simp only [h1, h2, h3, decide_true, decide_false, Bool.true_and, Bool.false_and,
      Bool.and_true, Bool.and_false, Bool.or_true, Bool.true_or, Bool.or_false,
      Bool.false_or, decide_eq_true_eq, decide_eq_false_iff_not] <;> omega

theorem dec_med {c k : Nat} (ax : Fin k → Option (Fin c)) (bs : Fin k → Bool) (th : Fin k → Nat)
    (a b d : Fin c → Nat) :
    dec ax bs th (smF a b d) = wmF (dec ax bs th a) (dec ax bs th b) (dec ax bs th d) := by
  funext i
  show dec ax bs th (smF a b d) i = maj (dec ax bs th a i) (dec ax bs th b i) (dec ax bs th d i)
  rcases h : ax i with _ | j
  · simp only [dec, h, Option.elim]; unfold maj; cases bs i <;> rfl
  · simp only [dec, h, Option.elim]
    have e : decide (th i ≤ smF a b d j) =
        maj (decide (th i ≤ a j)) (decide (th i ≤ b j)) (decide (th i ≤ d j)) := thr_med _ _ _ _
    rw [e]
    unfold maj
    cases bs i <;> cases decide (th i ≤ a j) <;> cases decide (th i ≤ b j) <;>
      cases decide (th i ≤ d j) <;> rfl

end PEqualNP.Outside.L_meta_61189

namespace PEqualNP.Outside.L_meta_61189

def dist {c : Nat} (a b : Fin c → Nat) : Nat := ∑ j, ((a j - b j) + (b j - a j))

theorem dist_split {c : Nat} (a b m : Fin c → Nat) :
    dist a (smF a b m) + dist (smF a b m) b = dist a b := by
  unfold dist
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  unfold smF med
  omega

theorem dist_zero {c : Nat} (a b : Fin c → Nat) (h : dist a b = 0) : a = b := by
  unfold dist at h
  rw [Finset.sum_eq_zero_iff] at h
  funext j
  have := h j (Finset.mem_univ j)
  omega

section Acc

variable {c k : Nat} (T : (Fin k → Bool) → Prop) (Sg : (Fin c → Nat) → (Fin k → Bool) → Prop)

theorem bit_thr
    (hst : ∀ a b d x y z, Sg a x → Sg b y → Sg d z → Sg (smF a b d) (wmF x y z))
    (hfun : ∀ s x y, Sg s x → Sg s y → x = y)
    (hT : ∀ s x, Sg s x → T x) (hsur : ∀ x, T x → ∃ s, Sg s x) (i : Fin k) :
    (∀ x y, T x → T y → x i = y i) ∨
      ∃ (j : Fin c) (f : Bool) (t : Nat), ∀ m w, Sg m w → (xor (w i) f = true ↔ t ≤ m j) := by
  by_cases hc : ∀ x y, T x → T y → x i = y i
  · exact Or.inl hc
  right
  push_neg at hc
  obtain ⟨x, y, hx, hy, hxy⟩ := hc
  obtain ⟨p, q, hp, hq, hpi, hqi⟩ : ∃ p q, T p ∧ T q ∧ p i = true ∧ q i = false := by
    cases h1 : x i <;> cases h2 : y i
    · exact absurd (h1.trans h2.symm) hxy
    · exact ⟨y, x, hy, hx, h2, h1⟩
    · exact ⟨x, y, hx, hy, h1, h2⟩
    · exact absurd (h1.trans h2.symm) hxy
  obtain ⟨sp, hsp⟩ := hsur p hp
  obtain ⟨sq, hsq⟩ := hsur q hq
  classical
  have hQ : ∃ n, ∃ a b xa xb, Sg a xa ∧ Sg b xb ∧ xa i = true ∧ xb i = false ∧ dist a b = n :=
    ⟨_, sp, sq, p, q, hsp, hsq, hpi, hqi, rfl⟩
  obtain ⟨a, b, xa, xb, ha, hb, hai, hbi, hd⟩ := Nat.find_spec hQ
  have hmin : ∀ a' b' xa' xb', Sg a' xa' → Sg b' xb' → xa' i = true → xb' i = false →
      Nat.find hQ ≤ dist a' b' := by
    intro a' b' xa' xb' h1 h2 h3 h4
    exact Nat.find_min' hQ ⟨a', b', xa', xb', h1, h2, h3, h4, rfl⟩
  have key : ∀ m w, Sg m w → (w i = true → smF a b m = a) ∧ (w i = false → smF a b m = b) := by
    intro m w hm
    have hp' := hst a b m xa xb w ha hb hm
    have hbit : wmF xa xb w i = w i := by
      unfold wmF maj; rw [hai, hbi]; cases w i <;> rfl
    have hs := dist_split a b m
    constructor
    · intro hw
      have := hmin _ _ _ _ hp' hb (hbit.trans hw) hbi
      exact (dist_zero _ _ (by omega)).symm
    · intro hw
      have := hmin _ _ _ _ ha hp' hai (hbit.trans hw)
      exact dist_zero _ _ (by omega)
  have hne : a ≠ b := by
    intro hab
    subst hab
    have := hfun a xa xb ha hb
    rw [this, hbi] at hai
    exact Bool.noConfusion hai
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hne
  rcases Nat.lt_or_gt_of_ne hj with hlt | hgt
  · refine ⟨j, true, b j, fun m w hm => ?_⟩
    have k1 := fun h => congrFun ((key m w hm).1 h) j
    have k2 := fun h => congrFun ((key m w hm).2 h) j
    simp only [smF, med] at k1 k2
    cases hw : w i
    · have := k2 hw; simp only [Bool.false_xor]; constructor <;> intro _ <;> first | trivial | omega
    · have := k1 hw; simp only [Bool.true_xor, Bool.not_true]
      constructor
      · intro h; exact Bool.noConfusion h
      · intro h; omega
  · refine ⟨j, false, a j, fun m w hm => ?_⟩
    have k1 := fun h => congrFun ((key m w hm).1 h) j
    have k2 := fun h => congrFun ((key m w hm).2 h) j
    simp only [smF, med] at k1 k2
    cases hw : w i
    · have := k2 hw; simp only [Bool.false_xor]
      constructor
      · intro h; exact Bool.noConfusion h
      · intro h; omega
    · have := k1 hw; simp only [Bool.true_xor, Bool.not_false]; constructor <;> intro _ <;> first | trivial | omega

theorem acc_blocks
    (hst : ∀ a b d x y z, Sg a x → Sg b y → Sg d z → Sg (smF a b d) (wmF x y z))
    (hfun : ∀ s x y, Sg s x → Sg s y → x = y)
    (hT : ∀ s x, Sg s x → T x) (hsur : ∀ x, T x → ∃ s, Sg s x) :
    ∃ (axis : Fin k → Option (Fin c)) (flip : Fin k → Bool),
      (∀ i, axis i = none → ∀ x y, T x → T y → x i = y i) ∧
      ∀ j x y, T x → T y → LEt axis flip j x y ∨ LEt axis flip j y x := by
  have h : ∀ i, ∃ (o : Option (Fin c)) (f : Bool),
      (o = none → ∀ x y, T x → T y → x i = y i) ∧
      ∀ j, o = some j → ∃ t : Nat, ∀ m w, Sg m w → (xor (w i) f = true ↔ t ≤ m j) := by
    intro i
    rcases bit_thr T Sg hst hfun hT hsur i with h1 | ⟨j, f, t, h2⟩
    · exact ⟨none, false, fun _ => h1, fun j hj => by simp at hj⟩
    · refine ⟨some j, f, fun hn => by simp at hn, fun j' hj' => ?_⟩
      cases hj'
      exact ⟨t, h2⟩
  choose ax fl hc ht using h
  refine ⟨ax, fl, fun i hi => hc i hi, ?_⟩
  intro j x y hx hy
  obtain ⟨s, hs⟩ := hsur x hx
  obtain ⟨s', hs'⟩ := hsur y hy
  have gen : ∀ u v su sv, Sg su u → Sg sv v → su j ≤ sv j → LEt ax fl j u v := by
    intro u v su sv hu hv hle
    rw [LEt_iff]
    intro i hi hb
    obtain ⟨t, htt⟩ := ht i j hi
    exact (htt sv v hv).2 (le_trans ((htt su u hu).1 hb) hle)
  rcases le_total (s j) (s' j) with h1 | h1
  · exact Or.inl (gen x y s s' hs hs' h1)
  · exact Or.inr (gen y x s' s hs' hs h1)

end Acc

end PEqualNP.Outside.L_meta_61189

namespace PEqualNP.Outside.L_meta_61189

theorem ite_dec (a t : Nat) [d : Decidable (a < t)] (b : Bool) :
    (if a < t then b else !b) = xor b (decide (t ≤ a)) := by
  by_cases h : a < t
  · rw [if_pos h]
    have : ¬ t ≤ a := by omega
    simp [this]
  · rw [if_neg h]
    have : t ≤ a := by omega
    simp [this]

section Final

variable {c k : Nat} (T : (Fin k → Bool) → Prop)

theorem blocks_acc (hT0 : ∃ x, T x) (hTm : ∀ x y z, T x → T y → T z → T (wmF x y z))
    (ax : Fin k → Option (Fin c)) (fl : Fin k → Bool)
    (hc : ∀ i, ax i = none → ∀ x y, T x → T y → x i = y i)
    (hch : ∀ j x y, T x → T y → LEt ax fl j x y ∨ LEt ax fl j y x) :
    ∃ A B : (Fin c → Nat) → (Fin k → Bool) → Prop,
      (∀ a b d x y z, A a x → A b y → A d z → A (smF a b d) (wmF x y z)) ∧
      (∀ a b d x y z, B a x → B b y → B d z → B (smF a b d) (wmF x y z)) ∧
      ∀ x y, (∃ s, A s x ∧ B s y) ↔ T x ∧ x = y := by
  obtain ⟨x0, hx0⟩ := hT0
  obtain ⟨bs, th, hR⟩ := thresholds T ax fl hch hc x0 hx0
  let A : (Fin c → Nat) → (Fin k → Bool) → Prop := fun s x =>
    (∀ u v, ∃ w, T w ∧ cnt ax fl u w = s u ∧ cnt ax fl v w = s v) ∧ x = dec ax bs th s
  have hst : ∀ a b d x y z, A a x → A b y → A d z → A (smF a b d) (wmF x y z) := by
    rintro a b d x y z ⟨ha, hx⟩ ⟨hb, hy⟩ ⟨hd, hz⟩
    refine ⟨?_, ?_⟩
    · intro u v
      obtain ⟨w1, h1, e1u, e1v⟩ := ha u v
      obtain ⟨w2, h2, e2u, e2v⟩ := hb u v
      obtain ⟨w3, h3, e3u, e3v⟩ := hd u v
      refine ⟨wmF w1 w2 w3, hTm _ _ _ h1 h2 h3, ?_, ?_⟩
      · rw [cnt_med T ax fl hch w1 w2 w3 h1 h2 h3 u, e1u, e2u, e3u]; rfl
      · rw [cnt_med T ax fl hch w1 w2 w3 h1 h2 h3 v, e1v, e2v, e3v]; rfl
    · rw [hx, hy, hz, dec_med]
  refine ⟨A, A, hst, hst, ?_⟩
  intro x y
  constructor
  · rintro ⟨s, ⟨hp, hx⟩, ⟨_, hy⟩⟩
    obtain ⟨w, hw, hwj⟩ := helly T ax fl hch hTm x0 hx0 s hp
    have hdw : dec ax bs th s = w := by
      funext i
      rw [hR w hw i]
      have : (fun j => cnt ax fl j w) = s := funext hwj
      rw [this]
    refine ⟨?_, hx.trans hy.symm⟩
    rw [hx, hdw]; exact hw
  · rintro ⟨hx, rfl⟩
    refine ⟨fun j => cnt ax fl j x, ⟨fun u v => ⟨x, hx, rfl, rfl⟩, funext (hR x hx)⟩,
      ⟨fun u v => ⟨x, hx, rfl, rfl⟩, funext (hR x hx)⟩⟩

theorem blocks_rep [dlt : ∀ a b : Nat, Decidable (a < b)]
    (hT0 : ∃ x, T x) (hTm : ∀ x y z, T x → T y → T z → T (wmF x y z))
    (ax : Fin k → Option (Fin c)) (fl : Fin k → Bool)
    (hc : ∀ i, ax i = none → ∀ x y, T x → T y → x i = y i)
    (hch : ∀ j x y, T x → T y → LEt ax fl j x y ∨ LEt ax fl j y x) :
    ∃ (rank : (Fin k → Bool) → Fin c → Fin (k+1)) (axis : Fin k → Option (Fin c))
      (cut : Fin k → Nat) (base : Fin k → Bool),
      (∀ x y z, T x → T y → T z → ∀ j,
        (rank (wmF x y z) j).val = med (rank x j).val (rank y j).val (rank z j).val) ∧
      ∀ x y, (∃ s : Fin c → Fin (k+1),
        (∀ j, ∃ w, T w ∧ rank w j = s j) ∧
        (∀ u v, ∃ w, T w ∧ rank w u = s u ∧ rank w v = s v) ∧
        ∀ i, (axis i = none → x i = base i ∧ y i = base i) ∧
          (∀ j, axis i = some j →
            x i = (if (s j).val < cut i then base i else !(base i)) ∧
            y i = (if (s j).val < cut i then base i else !(base i)))) ↔ T x ∧ x = y := by
  obtain ⟨x0, hx0⟩ := hT0
  obtain ⟨bs, th, hR⟩ := thresholds T ax fl hch hc x0 hx0
  refine ⟨fun w j => ⟨cnt ax fl j w, Nat.lt_succ_of_le (cnt_le_k ax fl j w)⟩, ax, th, bs, ?_, ?_⟩
  · intro x y z hx hy hz j
    exact cnt_med T ax fl hch x y z hx hy hz j
  intro x y
  constructor
  · rintro ⟨s, -, hpair, hdec⟩
    obtain ⟨w, hw, hwj⟩ := helly T ax fl hch hTm x0 hx0 (fun j => (s j).val) (fun u v => by
      obtain ⟨w, hw, h1, h2⟩ := hpair u v
      exact ⟨w, hw, congrArg Fin.val h1, congrArg Fin.val h2⟩)
    have hxw : ∀ i, x i = w i ∧ y i = w i := by
      intro i
      rw [hR w hw i]
      unfold dec
      rcases h : ax i with _ | j
      · simp only [Option.elim]; exact (hdec i).1 h
      · simp only [Option.elim]
        have := (hdec i).2 j h
        rw [ite_dec] at this
        simp only [hwj j]
        exact this
    have e1 : x = w := funext fun i => (hxw i).1
    have e2 : y = w := funext fun i => (hxw i).2
    exact ⟨e1 ▸ hw, e1.trans e2.symm⟩
  · rintro ⟨hx, rfl⟩
    refine ⟨fun j => ⟨cnt ax fl j x, Nat.lt_succ_of_le (cnt_le_k ax fl j x)⟩,
      fun j => ⟨x, hx, rfl⟩, fun u v => ⟨x, hx, rfl, rfl⟩, fun i => ⟨fun h => ?_, fun j h => ?_⟩⟩
    · have := hR x hx i
      unfold dec at this
      rw [h] at this
      simp only [Option.elim] at this
      exact ⟨this, this⟩
    · have := hR x hx i
      unfold dec at this
      rw [h] at this
      simp only [Option.elim] at this
      rw [ite_dec]
      exact ⟨this, this⟩

end Final

end PEqualNP.Outside.L_meta_61189

theorem PEqualNP.Outside.L_meta_61189 : (letI : ∀ p : Prop, Decidable p := Classical.propDecidable
∀ c k : Nat, let C := Fin c
  let I := Fin k
  let W := I → Bool
  let S := C → Nat
  let D := Fin (k+1)
  let med := fun a b d : Nat => max (min a b) (min (max a b) d)
  let sm := fun (a b d : S) j => med (a j) (b j) (d j)
  let wm := fun (a b d : W) i => (a i && b i) || (a i && d i) || (b i && d i)
  let stable := fun (H : S → W → Prop) => ∀ a b d x y z,
    H a x → H b y → H d z → H (sm a b d) (wm x y z)
  ∀ T : W → Prop, (∃ x, T x) → (∀ x y z, T x → T y → T z → T (wm x y z)) →
    let accepts := ∃ A B : S → W → Prop, stable A ∧ stable B ∧
      ∀ x y, (∃ s, A s x ∧ B s y) ↔ T x ∧ x = y
    let blocks := ∃ (axis : I → Option C) (flip : I → Bool),
      (∀ i, axis i = none → ∀ x y, T x → T y → x i = y i) ∧
      ∀ j x y, T x → T y →
        let le := fun (u v : W) => ∀ i, axis i = some j →
          (xor (u i) (flip i)).toNat ≤ (xor (v i) (flip i)).toNat
        le x y ∨ le y x
    (accepts ↔ blocks) ∧ (blocks →
      ∃ (rank : W → C → D) (axis : I → Option C) (cut : I → Nat) (base : I → Bool),
        (∀ x y z, T x → T y → T z → ∀ j,
          (rank (wm x y z) j).val = med (rank x j).val (rank y j).val (rank z j).val) ∧
        ∀ x y, (∃ s : C → D,
          (∀ j, ∃ w, T w ∧ rank w j = s j) ∧
          (∀ u v, ∃ w, T w ∧ rank w u = s u ∧ rank w v = s v) ∧
          ∀ i, (axis i = none → x i = base i ∧ y i = base i) ∧
            (∀ j, axis i = some j →
              let b := if (s j).val < cut i then base i else !(base i)
              x i = b ∧ y i = b)) ↔ T x ∧ x = y)) := by
  intro c k C I W S D med sm wm stable T hT0 hTm accepts blocks
  refine ⟨⟨fun h => ?_, fun h => ?_⟩, fun h => ?_⟩
  · obtain ⟨A, B, hA, hB, hAB⟩ := h
    exact PEqualNP.Outside.L_meta_61189.acc_blocks T (fun s x => A s x ∧ B s x)
      (fun a b d x y z h1 h2 h3 => ⟨hA a b d x y z h1.1 h2.1 h3.1, hB a b d x y z h1.2 h2.2 h3.2⟩)
      (fun s x y h1 h2 => ((hAB x y).1 ⟨s, h1.1, h2.2⟩).2)
      (fun s x h => ((hAB x x).1 ⟨s, h.1, h.2⟩).1)
      (fun x hx => (hAB x x).2 ⟨hx, rfl⟩)
  · obtain ⟨ax, fl, hc, hch⟩ := h
    exact PEqualNP.Outside.L_meta_61189.blocks_acc T hT0 hTm ax fl hc hch
  · obtain ⟨ax, fl, hc, hch⟩ := h
    exact PEqualNP.Outside.L_meta_61189.blocks_rep (dlt := fun a b => Classical.propDecidable _)
      T hT0 hTm ax fl hc hch
