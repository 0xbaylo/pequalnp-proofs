import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2265

def st (a c : Fin 3) : ℤ := if (a.val+1) % 3 = c.val then 1 else -1

def ink (n : ℕ) : Fin 3 := Fin.ofNat 3 n

theorem ink_val (n : ℕ) : (ink n).val = n % 3 := rfl

def HX (f : ℕ → ℕ → Fin 3) (x y n : ℕ) : ℤ := ∑ i ∈ Finset.range n, st (f (x+i) y) (f (x+i+1) y)

def VY (f : ℕ → ℕ → Fin 3) (x y n : ℕ) : ℤ := ∑ i ∈ Finset.range n, st (f x (y+i)) (f x (y+i+1))

def R (f : ℕ → ℕ → Fin 3) (x y m n : ℕ) : ℤ :=
  HX f x y m + VY f (x+m) y n - HX f x (y+n) m - VY f x y n

def Pr (f : ℕ → ℕ → Fin 3) (x y m n : ℕ) : Prop :=
  (∀ i < m, ∀ k ≤ n, f (x+i) (y+k) ≠ f (x+i+1) (y+k)) ∧
  (∀ i ≤ m, ∀ k < n, f (x+i) (y+k) ≠ f (x+i) (y+k+1))

theorem st_le (a c : Fin 3) : st a c ≤ 1 := by
  unfold st; split_ifs <;> norm_num

theorem st_mod : ∀ a c : Fin 3, a ≠ c →
    st a c ≤ 1 ∧ -1 ≤ st a c ∧ st a c % 2 = 1 ∧ (st a c - (c.val : ℤ) + (a.val : ℤ)) % 3 = 0 := by
  unfold st; decide

theorem unit_sq : ∀ a b c d : Fin 3, a ≠ b → b ≠ c → d ≠ c → a ≠ d →
    st a b + st b c - st d c - st a d = 0 := by
  unfold st; decide

theorem st_ink_up (a c : ℕ) (h : c % 3 = (a+1) % 3) : st (ink a) (ink c) = 1 := by
  unfold st
  rw [if_pos]
  simp only [ink_val]; omega

theorem st_ink_dn (a c : ℕ) (h : (c+1) % 3 = a % 3) : st (ink a) (ink c) = -1 := by
  unfold st
  rw [if_neg]
  simp only [ink_val]; omega

theorem ink_ne (a c : ℕ) (h : a % 3 ≠ c % 3) : ink a ≠ ink c := by
  intro e
  have := congrArg Fin.val e
  simp only [ink_val] at this
  exact h this

theorem HX_add (f : ℕ → ℕ → Fin 3) (x y m m' : ℕ) :
    HX f x y (m+m') = HX f x y m + HX f (x+m) y m' := by
  unfold HX
  rw [Finset.sum_range_add]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [← Nat.add_assoc]

theorem VY_add (f : ℕ → ℕ → Fin 3) (x y n n' : ℕ) :
    VY f x y (n+n') = VY f x y n + VY f x (y+n) n' := by
  unfold VY
  rw [Finset.sum_range_add]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [← Nat.add_assoc]

theorem R_addx (f : ℕ → ℕ → Fin 3) (x y m m' n : ℕ) :
    R f x y (m+m') n = R f x y m n + R f (x+m) y m' n := by
  unfold R
  rw [HX_add, HX_add, ← Nat.add_assoc]
  ring

theorem R_addy (f : ℕ → ℕ → Fin 3) (x y m n n' : ℕ) :
    R f x y m (n+n') = R f x y m n + R f x (y+n) m n' := by
  unfold R
  rw [VY_add, VY_add, ← Nat.add_assoc]
  ring

theorem HX2 (f : ℕ → ℕ → Fin 3) (x y : ℕ) :
    HX f x y 2 = st (f x y) (f (x+1) y) + st (f (x+1) y) (f (x+2) y) := by
  simp only [HX, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, add_zero]

theorem VY2 (f : ℕ → ℕ → Fin 3) (x y : ℕ) :
    VY f x y 2 = st (f x y) (f x (y+1)) + st (f x (y+1)) (f x (y+2)) := by
  simp only [VY, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, add_zero]

theorem HX3 (f : ℕ → ℕ → Fin 3) (x y : ℕ) :
    HX f x y 3 = st (f x y) (f (x+1) y) + st (f (x+1) y) (f (x+2) y)
      + st (f (x+2) y) (f (x+3) y) := by
  simp only [HX, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, add_zero]

theorem HX_up (f : ℕ → ℕ → Fin 3) (x y n : ℕ)
    (h : ∀ i < n, st (f (x+i) y) (f (x+i+1) y) = 1) : HX f x y n = n := by
  unfold HX
  rw [Finset.sum_congr rfl (fun i hi => h i (Finset.mem_range.1 hi))]
  simp

theorem VY_up (f : ℕ → ℕ → Fin 3) (x y n : ℕ)
    (h : ∀ i < n, st (f x (y+i)) (f x (y+i+1)) = 1) : VY f x y n = n := by
  unfold VY
  rw [Finset.sum_congr rfl (fun i hi => h i (Finset.mem_range.1 hi))]
  simp

theorem VY_le (f : ℕ → ℕ → Fin 3) (x y n : ℕ) : VY f x y n ≤ n := by
  unfold VY
  calc ∑ i ∈ Finset.range n, st (f x (y+i)) (f x (y+i+1))
      ≤ ∑ i ∈ Finset.range n, (1:ℤ) := Finset.sum_le_sum (fun i _ => st_le _ _)
    _ = n := by simp

theorem R_unit (f : ℕ → ℕ → Fin 3) (x y : ℕ) (h : Pr f x y 1 1) : R f x y 1 1 = 0 := by
  obtain ⟨h1, h2⟩ := h
  have a1 := h1 0 (by omega) 0 (by omega)
  have a2 := h1 0 (by omega) 1 (by omega)
  have a3 := h2 0 (by omega) 0 (by omega)
  have a4 := h2 1 (by omega) 0 (by omega)
  simp only [Nat.add_zero] at a1 a2 a3 a4
  have := unit_sq (f x y) (f (x+1) y) (f (x+1) (y+1)) (f x (y+1)) a1 a4 a2 a3
  simp only [R, HX, VY, Finset.sum_range_one, Nat.add_zero]
  linarith

theorem rect1 (f : ℕ → ℕ → Fin 3) (x y : ℕ) : ∀ n, Pr f x y 1 n → R f x y 1 n = 0 := by
  intro n
  induction n with
  | zero => intro _; simp [R, VY]
  | succ n ih =>
    intro h
    rw [R_addy, ih ⟨fun i hi k hk => h.1 i hi k (by omega), fun i hi k hk => h.2 i hi k (by omega)⟩,
      R_unit f x (y+n) ⟨fun i hi k hk => by
        have := h.1 i hi (n+k) (by omega)
        simpa only [← Nat.add_assoc] using this, fun i hi k hk => by
        have := h.2 i hi (n+k) (by omega)
        simpa only [← Nat.add_assoc] using this⟩]
    rfl

theorem rect0 (f : ℕ → ℕ → Fin 3) (x y n : ℕ) : ∀ m, Pr f x y m n → R f x y m n = 0 := by
  intro m
  induction m with
  | zero => intro _; simp [R, HX]
  | succ m ih =>
    intro h
    rw [R_addx, ih ⟨fun i hi k hk => h.1 i (by omega) k hk, fun i hi k hk => h.2 i (by omega) k hk⟩,
      rect1 f (x+m) y n ⟨fun i hi k hk => by
        have := h.1 (m+i) (by omega) k hk
        simpa only [← Nat.add_assoc] using this, fun i hi k hk => by
        have := h.2 (m+i) (by omega) k hk
        simpa only [← Nat.add_assoc] using this⟩]
    rfl

def kp (s b : ℕ) (x y : ℕ) : Prop :=
  ¬ ∃ j i : Fin s, j.val*(b+2)+b+1 = x ∧ i.val*(b+2)+b+1 = y

theorem noc (b q j x : ℕ) (h1 : q*(b+2) ≤ x) (h2 : x ≤ q*(b+2)+b) : j*(b+2)+b+1 ≠ x := by
  intro h
  rcases Nat.lt_or_ge j q with hj | hj
  · have := Nat.mul_le_mul_right (b+2) (Nat.succ_le_of_lt hj)
    rw [Nat.succ_mul] at this; omega
  · have := Nat.mul_le_mul_right (b+2) hj; omega

theorem kp_col (s b q x y : ℕ) (h1 : q*(b+2) ≤ x) (h2 : x ≤ q*(b+2)+b) : kp s b x y := by
  rintro ⟨j, i, hj, hi⟩; exact noc b q j x h1 h2 hj

theorem kp_row (s b q x y : ℕ) (h1 : q*(b+2) ≤ y) (h2 : y ≤ q*(b+2)+b) : kp s b x y := by
  rintro ⟨j, i, hj, hi⟩; exact noc b q i y h1 h2 hi

def Good (s b : ℕ) (f : ℕ → ℕ → Fin 3) : Prop :=
  (∀ x y, x < s*(b+2)+b → y ≤ s*(b+2)+b → kp s b x y → kp s b (x+1) y → f x y ≠ f (x+1) y) ∧
  (∀ x y, x ≤ s*(b+2)+b → y < s*(b+2)+b → kp s b x y → kp s b x (y+1) → f x y ≠ f x (y+1))

theorem pr_cols (s b : ℕ) (f : ℕ → ℕ → Fin 3) (hg : Good s b f) (x0 y0 m n q : ℕ)
    (h1 : q*(b+2) ≤ x0) (h2 : x0 + m ≤ q*(b+2)+b) (hD : x0 + m ≤ s*(b+2)+b)
    (hn : y0 + n ≤ s*(b+2)+b) : Pr f x0 y0 m n :=
  ⟨fun i hi k hk => hg.1 _ _ (by omega) (by omega) (kp_col s b q _ _ (by omega) (by omega))
      (kp_col s b q _ _ (by omega) (by omega)),
   fun i hi k hk => hg.2 _ _ (by omega) (by omega) (kp_col s b q _ _ (by omega) (by omega))
      (kp_col s b q _ _ (by omega) (by omega))⟩

theorem pr_rows (s b : ℕ) (f : ℕ → ℕ → Fin 3) (hg : Good s b f) (x0 y0 m n q : ℕ)
    (h1 : q*(b+2) ≤ y0) (h2 : y0 + n ≤ q*(b+2)+b) (hD : x0 + m ≤ s*(b+2)+b)
    (hn : y0 + n ≤ s*(b+2)+b) : Pr f x0 y0 m n :=
  ⟨fun i hi k hk => hg.1 _ _ (by omega) (by omega) (kp_row s b q _ _ (by omega) (by omega))
      (kp_row s b q _ _ (by omega) (by omega)),
   fun i hi k hk => hg.2 _ _ (by omega) (by omega) (kp_row s b q _ _ (by omega) (by omega))
      (kp_row s b q _ _ (by omega) (by omega))⟩

def wN (b : ℕ) (f : ℕ → ℕ → Fin 3) (j i : ℕ) : ℤ := R f (j*(b+2)+b) (i*(b+2)+b) 2 2

theorem sum_lt_succ (s r : ℕ) (hr : r < s) (W : ℕ → ℤ) :
    ∑ i ∈ Finset.range s, (if i < r+1 then W i else 0)
      = (∑ i ∈ Finset.range s, if i < r then W i else 0) + W r := by
  have : ∀ i, (if i < r+1 then W i else 0)
      = (if i < r then W i else 0) + (if i = r then W i else 0) := by
    intro i
    by_cases h1 : i < r
    · rw [if_pos h1, if_pos (by omega), if_neg (by omega)]; simp
    · by_cases h2 : i = r
      · rw [if_neg h1, if_pos (by omega), if_pos h2]; simp
      · rw [if_neg h1, if_neg (by omega), if_neg h2]; simp
  rw [Finset.sum_congr rfl (fun i _ => this i), Finset.sum_add_distrib, Finset.sum_ite_eq',
    if_pos (Finset.mem_range.2 hr)]

theorem sum_lt_full (s : ℕ) (W : ℕ → ℤ) :
    ∑ i ∈ Finset.range s, (if i < s then W i else 0) = ∑ i ∈ Finset.range s, W i :=
  Finset.sum_congr rfl (fun i hi => if_pos (Finset.mem_range.1 hi))

theorem stokes_col (s b : ℕ) (f : ℕ → ℕ → Fin 3) (hg : Good s b f) (q : ℕ) (hq : q < s) :
    ∀ r ≤ s, R f (q*(b+2)+b) 0 2 (r*(b+2))
      = ∑ i ∈ Finset.range s, if i < r then wN b f q i else 0 := by
  have hq1 := Nat.mul_le_mul_right (b+2) (Nat.succ_le_of_lt hq)
  rw [Nat.succ_mul] at hq1
  intro r
  induction r with
  | zero => intro _; simp [R, VY]
  | succ r ih =>
    intro hr
    have hr1 := Nat.mul_le_mul_right (b+2) (Nat.succ_le_of_lt hr)
    rw [Nat.succ_mul] at hr1
    have e : (r+1)*(b+2) = r*(b+2) + b + 2 := by ring
    rw [e, R_addy, R_addy, ih (by omega), sum_lt_succ s r (by omega)]
    have z := rect0 f (q*(b+2)+b) (0 + r*(b+2)) b 2
      (pr_rows s b f hg _ _ _ _ r (by omega) (by omega) (by omega) (by omega))
    rw [z]
    simp only [wN, Nat.zero_add, add_zero]

theorem stokes_col_total (s b : ℕ) (f : ℕ → ℕ → Fin 3) (hg : Good s b f) (q : ℕ) (hq : q < s) :
    R f (q*(b+2)+b) 0 2 (s*(b+2)+b) = ∑ i ∈ Finset.range s, wN b f q i := by
  have hq1 := Nat.mul_le_mul_right (b+2) (Nat.succ_le_of_lt hq)
  rw [Nat.succ_mul] at hq1
  rw [R_addy, stokes_col s b f hg q hq s le_rfl, sum_lt_full]
  have z := rect0 f (q*(b+2)+b) (0 + s*(b+2)) b 2
    (pr_rows s b f hg _ _ _ _ s (by omega) (by omega) (by omega) (by omega))
  rw [z, add_zero]

theorem stokes (s b : ℕ) (f : ℕ → ℕ → Fin 3) (hg : Good s b f) :
    ∀ q ≤ s, R f 0 0 (q*(b+2)) (s*(b+2)+b)
      = ∑ j ∈ Finset.range s, if j < q then (∑ i ∈ Finset.range s, wN b f j i) else 0 := by
  intro q
  induction q with
  | zero => intro _; simp [R, HX]
  | succ q ih =>
    intro hq
    have hq1 := Nat.mul_le_mul_right (b+2) (Nat.succ_le_of_lt hq)
    rw [Nat.succ_mul] at hq1
    have e : (q+1)*(b+2) = q*(b+2) + b + 2 := by ring
    rw [e, R_addx, R_addx, ih (by omega), sum_lt_succ s q (by omega)]
    have z := rect0 f (0 + q*(b+2)) 0 (s*(b+2)+b) b
      (pr_cols s b f hg _ _ _ _ q (by omega) (by omega) (by omega) (by omega))
    rw [z, add_zero]
    have := stokes_col_total s b f hg q (by omega)
    simp only [Nat.zero_add] at this ⊢
    rw [this]

theorem stokes_cut (s b : ℕ) (hb : 2 ≤ b) (f : ℕ → ℕ → Fin 3) (hg : Good s b f) (q : ℕ)
    (hq : q ≤ s) : R f 0 0 (q*(b+2)+1) (s*(b+2)+b)
      = ∑ j ∈ Finset.range s, if j < q then (∑ i ∈ Finset.range s, wN b f j i) else 0 := by
  have hq1 := Nat.mul_le_mul_right (b+2) hq
  rw [R_addx, stokes s b f hg q hq]
  have z := rect0 f (0 + q*(b+2)) 0 (s*(b+2)+b) 1
    (pr_cols s b f hg _ _ _ _ q (by omega) (by omega) (by omega) (by omega))
  rw [z, add_zero]

theorem stokes_total (s b : ℕ) (f : ℕ → ℕ → Fin 3) (hg : Good s b f) :
    R f 0 0 (s*(b+2)+b) (s*(b+2)+b)
      = ∑ j ∈ Finset.range s, ∑ i ∈ Finset.range s, wN b f j i := by
  rw [R_addx, stokes s b f hg s le_rfl, sum_lt_full]
  have z := rect0 f (0 + s*(b+2)) 0 (s*(b+2)+b) b
    (pr_cols s b f hg _ _ _ _ s (by omega) (by omega) (by omega) (by omega))
  rw [z, add_zero]


def pre {s : ℕ} (A : Finset (Fin s)) (q : ℕ) : ℕ := (A.filter (fun j => j.val < q)).card

theorem pre_zero {s : ℕ} (A : Finset (Fin s)) : pre A 0 = 0 := by simp [pre]

theorem pre_ge {s : ℕ} (A : Finset (Fin s)) (q : ℕ) (hq : s ≤ q) : pre A q = A.card := by
  unfold pre
  rw [Finset.filter_true_of_mem]
  intro j _; omega

theorem pre_succ {s : ℕ} (A : Finset (Fin s)) (q : ℕ) (hq : q < s) :
    pre A (q+1) = pre A q + (if (⟨q,hq⟩ : Fin s) ∈ A then 1 else 0) := by
  by_cases h : (⟨q,hq⟩ : Fin s) ∈ A
  · have e : A.filter (fun j => j.val < q+1) = insert ⟨q,hq⟩ (A.filter (fun j => j.val < q)) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨h1, h2⟩
        by_cases e : j.val = q
        · left; exact Fin.ext e
        · right; exact ⟨h1, by omega⟩
      · rintro (rfl | ⟨h1, h2⟩)
        · exact ⟨h, by simp⟩
        · exact ⟨h1, by omega⟩
    unfold pre
    rw [e, Finset.card_insert_of_notMem (by simp), if_pos h]
  · have e : A.filter (fun j => j.val < q+1) = A.filter (fun j => j.val < q) := by
      apply Finset.filter_congr
      intro j hj
      constructor
      · intro h1
        by_contra h2
        have : j = ⟨q,hq⟩ := Fin.ext (show j.val = q by omega)
        exact h (this ▸ hj)
      · intro h1; omega
    unfold pre
    rw [e, if_neg h]; rfl

theorem mul_window (w j q r r' : ℕ) (hr : r < w) (hr' : r' < w) (h : j*w + r = q*w + r') :
    j = q ∧ r = r' := by
  rcases Nat.lt_trichotomy j q with hj | hj | hj
  · have := Nat.mul_le_mul_right w (Nat.succ_le_of_lt hj); rw [Nat.succ_mul] at this; omega
  · subst hj; exact ⟨rfl, by omega⟩
  · have := Nat.mul_le_mul_right w (Nat.succ_le_of_lt hj); rw [Nat.succ_mul] at this; omega

def Def (s b : ℕ) (A : Finset (Fin s)) (off : ℕ) (v : ℕ → ℕ) : Prop :=
  (∀ x, (∃ j ∈ A, x + off = j.val*(b+2)+b+1) → v x = 1) ∧
  (∀ x, ¬(∃ j ∈ A, x + off = j.val*(b+2)+b+1) → (∃ j ∈ A, x + off = j.val*(b+2)+b+1+1) → v x = 2) ∧
  (∀ x, ¬(∃ j ∈ A, x + off = j.val*(b+2)+b+1) → ¬(∃ j ∈ A, x + off = j.val*(b+2)+b+1+1) → v x = 0)

theorem def_zero_mid {s b : ℕ} {A : Finset (Fin s)} {off : ℕ} {v : ℕ → ℕ} (hD : Def s b A off v)
    (x q r' : ℕ) (hx : x + off = q*(b+2) + r') (h1 : 1 ≤ r') (h2 : r' ≤ b) : v x = 0 := by
  apply hD.2.2
  · rintro ⟨j, _, e⟩
    have := mul_window (b+2) j.val q (b+1) r' (by omega) (by omega) (by omega)
    omega
  · rintro ⟨j, _, e⟩
    have := mul_window (b+2) (j.val+1) q 0 r' (by omega) (by omega) (by rw [Nat.succ_mul]; omega)
    omega

theorem def_zero_small {s b : ℕ} {A : Finset (Fin s)} {off : ℕ} {v : ℕ → ℕ} (hD : Def s b A off v)
    (x : ℕ) (hx : x + off < b + 1) : v x = 0 := by
  apply hD.2.2 <;> rintro ⟨j, _, e⟩ <;> omega

theorem def_one {s b : ℕ} {A : Finset (Fin s)} {off : ℕ} {v : ℕ → ℕ} (hD : Def s b A off v)
    (x q : ℕ) (hq : q < s) (hA : (⟨q,hq⟩ : Fin s) ∈ A) (hx : x + off = q*(b+2)+b+1) : v x = 1 :=
  hD.1 x ⟨⟨q,hq⟩, hA, hx⟩

theorem def_two {s b : ℕ} {A : Finset (Fin s)} {off : ℕ} {v : ℕ → ℕ} (hD : Def s b A off v)
    (x q : ℕ) (hq : q < s) (hA : (⟨q,hq⟩ : Fin s) ∈ A) (hx : x + off = q*(b+2)+b+1+1) : v x = 2 := by
  apply hD.2.1 x _ ⟨⟨q,hq⟩, hA, hx⟩
  rintro ⟨j, _, e⟩
  have := mul_window (b+2) (q+1) j.val 0 (b+1) (by omega) (by omega) (by rw [Nat.succ_mul]; omega)
  omega

theorem def_none {s b : ℕ} {A : Finset (Fin s)} {off : ℕ} {v : ℕ → ℕ} (hD : Def s b A off v)
    (x q : ℕ) (hA : ∀ hq : q < s, (⟨q,hq⟩ : Fin s) ∉ A)
    (hx : x + off = q*(b+2)+b+1 ∨ x + off = q*(b+2)+b+1+1) : v x = 0 := by
  apply hD.2.2
  · rintro ⟨⟨j, hjs⟩, hj, e⟩
    dsimp only at e
    rcases hx with hx | hx
    · have := (mul_window (b+2) j q (b+1) (b+1) (by omega) (by omega) (by omega)).1
      subst this
      exact hA hjs hj
    · have := mul_window (b+2) j (q+1) (b+1) 0 (by omega) (by omega) (by rw [Nat.succ_mul]; omega)
      omega
  · rintro ⟨⟨j, hjs⟩, hj, e⟩
    dsimp only at e
    rcases hx with hx | hx
    · have := mul_window (b+2) (j+1) q 0 (b+1) (by omega) (by omega) (by rw [Nat.succ_mul]; omega)
      omega
    · have := (mul_window (b+2) (j+1) (q+1) 0 0 (by omega) (by omega)
        (by rw [Nat.succ_mul, Nat.succ_mul]; omega)).1
      have : j = q := by omega
      subst this
      exact hA hjs hj

theorem rowseg (f : ℕ → ℕ → Fin 3) (y K a n1 n2 : ℕ) (v : ℕ → ℕ) (flag : Prop)
    (hf : ∀ x, a ≤ x → x ≤ a + (n1+3+n2) → f x y = ink (K + x + v x))
    (hv0 : ∀ x, a ≤ x → x ≤ a + (n1+3+n2) → x ≠ a+n1+1 → x ≠ a+n1+2 → v x = 0)
    (hv : (flag ∧ v (a+n1+1) = 1 ∧ v (a+n1+2) = 2) ∨ (¬flag ∧ v (a+n1+1) = 0 ∧ v (a+n1+2) = 0)) :
    (flag → HX f a y (n1+3+n2) = ((n1+3+n2 : ℕ) : ℤ) - 6) ∧
    (¬flag → HX f a y (n1+3+n2) = ((n1+3+n2 : ℕ) : ℤ)) := by
  have e1 : HX f a y n1 = n1 := by
    apply HX_up; intro i hi
    rw [hf (a+i) (by omega) (by omega), hf (a+i+1) (by omega) (by omega),
      hv0 (a+i) (by omega) (by omega) (by omega) (by omega),
      hv0 (a+i+1) (by omega) (by omega) (by omega) (by omega)]
    exact st_ink_up _ _ (by omega)
  have e3 : HX f (a+(n1+3)) y n2 = n2 := by
    apply HX_up; intro i hi
    rw [hf (a+(n1+3)+i) (by omega) (by omega), hf (a+(n1+3)+i+1) (by omega) (by omega),
      hv0 (a+(n1+3)+i) (by omega) (by omega) (by omega) (by omega),
      hv0 (a+(n1+3)+i+1) (by omega) (by omega) (by omega) (by omega)]
    exact st_ink_up _ _ (by omega)
  have v0 := hv0 (a+n1) (by omega) (by omega) (by omega) (by omega)
  have v3 := hv0 (a+n1+3) (by omega) (by omega) (by omega) (by omega)
  have f0 := hf (a+n1) (by omega) (by omega)
  have f1 := hf (a+n1+1) (by omega) (by omega)
  have f2 := hf (a+n1+2) (by omega) (by omega)
  have f3 := hf (a+n1+3) (by omega) (by omega)
  rw [HX_add, HX_add, e1, e3, HX3, f0, f1, f2, f3, v0, v3]
  rcases hv with ⟨hfl, w1, w2⟩ | ⟨hfl, w1, w2⟩
  · rw [w1, w2]
    refine ⟨fun _ => ?_, fun h => absurd hfl h⟩
    rw [st_ink_dn _ _ (by omega), st_ink_dn _ _ (by omega), st_ink_dn _ _ (by omega)]
    push_cast; ring
  · rw [w1, w2]
    refine ⟨fun h => absurd h hfl, fun _ => ?_⟩
    rw [st_ink_up _ _ (by omega), st_ink_up _ _ (by omega), st_ink_up _ _ (by omega)]
    push_cast; ring

theorem row_sum (s b : ℕ) (hb : 2 ≤ b) (A : Finset (Fin s)) (off : ℕ) (hoff : off ≤ 1)
    (v : ℕ → ℕ) (hD : Def s b A off v) (f : ℕ → ℕ → Fin 3) (y K : ℕ)
    (hf : ∀ x ≤ s*(b+2)+b, f x y = ink (K + x + v x)) :
    ∀ q ≤ s, HX f 0 y (q*(b+2)+1) = ((q*(b+2)+1 : ℕ) : ℤ) - 6 * (pre A q : ℤ) := by
  intro q
  induction q with
  | zero =>
    intro _
    have h0 := def_zero_small hD 0 (by omega)
    have h1 := def_zero_small hD 1 (by omega)
    simp only [Nat.zero_mul, Nat.zero_add, HX, Finset.sum_range_one, pre_zero]
    rw [hf 0 (by omega), hf 1 (by omega), h0, h1, st_ink_up _ _ (by omega)]
    norm_num
  | succ q ih =>
    intro hq
    have hq1 := Nat.mul_le_mul_right (b+2) (Nat.succ_le_of_lt hq)
    rw [Nat.succ_mul] at hq1
    have hqs : q < s := by omega
    obtain ⟨n1, hn1⟩ : ∃ n1, b = n1 + 1 + off := ⟨b - 1 - off, by omega⟩
    have e : (q+1)*(b+2)+1 = q*(b+2)+1 + (n1+3+off) := by rw [Nat.succ_mul]; omega
    have key := rowseg f y K (q*(b+2)+1) n1 off v ((⟨q,hqs⟩ : Fin s) ∈ A)
      (fun x h1 h2 => hf x (by omega))
      (fun x h1 h2 h3 h4 => by
        rcases Nat.lt_or_ge (x + off) (q*(b+2)+b+1) with h | h
        · exact def_zero_mid hD x q (x + off - q*(b+2)) (by omega) (by omega) (by omega)
        · exact def_zero_mid hD x (q+1) (x + off - (q+1)*(b+2)) (by rw [Nat.succ_mul]; omega)
            (by rw [Nat.succ_mul]; omega) (by rw [Nat.succ_mul]; omega))
      (by
        by_cases hA : (⟨q,hqs⟩ : Fin s) ∈ A
        · exact Or.inl ⟨hA, def_one hD _ q hqs hA (by omega), def_two hD _ q hqs hA (by omega)⟩
        · exact Or.inr ⟨hA, def_none hD _ q (fun _ => hA) (Or.inl (by omega)),
            def_none hD _ q (fun _ => hA) (Or.inr (by omega))⟩)
    rw [e, HX_add, ih (by omega), Nat.zero_add, pre_succ A q hqs]
    by_cases hA : (⟨q,hqs⟩ : Fin s) ∈ A
    · rw [key.1 hA, if_pos hA]; push_cast; ring
    · rw [key.2 hA, if_neg hA]; push_cast; ring

theorem row_total (s b : ℕ) (hb : 2 ≤ b) (A : Finset (Fin s)) (off : ℕ) (hoff : off ≤ 1)
    (v : ℕ → ℕ) (hD : Def s b A off v) (f : ℕ → ℕ → Fin 3) (y K : ℕ)
    (hf : ∀ x ≤ s*(b+2)+b, f x y = ink (K + x + v x)) :
    HX f 0 y (s*(b+2)+b) = ((s*(b+2)+b : ℕ) : ℤ) - 6 * (A.card : ℤ) := by
  have h := HX_add f 0 y (s*(b+2)+1) (b-1)
  have e : s*(b+2)+1 + (b-1) = s*(b+2)+b := by omega
  rw [e, row_sum s b hb A off hoff v hD f y K hf s le_rfl, pre_ge A s le_rfl] at h
  have hz : ∀ x, s*(b+2)+1 ≤ x → x ≤ s*(b+2)+b → v x = 0 := by
    intro x h1 h2
    rcases Nat.lt_or_ge (x + off) (s*(b+2)+b+1) with h | h
    · exact def_zero_mid hD x s (x + off - s*(b+2)) (by omega) (by omega) (by omega)
    · exact def_none hD x s (fun hq => absurd hq (lt_irrefl _)) (Or.inl (by omega))
  have h2 : HX f (0 + (s*(b+2)+1)) y (b-1) = ((b-1 : ℕ) : ℤ) := by
    apply HX_up; intro i hi
    rw [hf _ (by omega), hf _ (by omega), hz _ (by omega) (by omega), hz _ (by omega) (by omega)]
    exact st_ink_up _ _ (by omega)
  rw [h, h2]
  push_cast
  omega

theorem pr_h2 (f : ℕ → ℕ → Fin 3) (x y : ℕ) (h : Pr f x y 2 0) :
    f x y ≠ f (x+1) y ∧ f (x+1) y ≠ f (x+2) y := by
  have a := h.1 0 (by omega) 0 (by omega)
  have c := h.1 1 (by omega) 0 (by omega)
  exact ⟨a, c⟩

theorem pr_v2 (f : ℕ → ℕ → Fin 3) (x y : ℕ) (h : Pr f x y 0 2) :
    f x y ≠ f x (y+1) ∧ f x (y+1) ≠ f x (y+2) := by
  have a := h.2 0 (by omega) 0 (by omega)
  have c := h.2 0 (by omega) 1 (by omega)
  exact ⟨a, c⟩

theorem cyc_range (a1 a2 a3 a4 a5 a6 a7 a8 : Fin 3) (h1 : a1 ≠ a2) (h2 : a2 ≠ a3) (h3 : a3 ≠ a4)
    (h4 : a4 ≠ a5) (h5 : a7 ≠ a6) (h6 : a6 ≠ a5) (h7 : a1 ≠ a8) (h8 : a8 ≠ a7) :
    let w := st a1 a2 + st a2 a3 + (st a3 a4 + st a4 a5) - (st a7 a6 + st a6 a5)
      - (st a1 a8 + st a8 a7)
    w = -6 ∨ w = 0 ∨ w = 6 := by
  intro w
  have q1 := st_mod _ _ h1
  have q2 := st_mod _ _ h2
  have q3 := st_mod _ _ h3
  have q4 := st_mod _ _ h4
  have q5 := st_mod _ _ h5
  have q6 := st_mod _ _ h6
  have q7 := st_mod _ _ h7
  have q8 := st_mod _ _ h8
  omega

theorem wN_range (s b : ℕ) (f : ℕ → ℕ → Fin 3) (hg : Good s b f) (j i : ℕ) (hj : j < s)
    (hi : i < s) : wN b f j i = -6 ∨ wN b f j i = 0 ∨ wN b f j i = 6 := by
  have hj1 := Nat.mul_le_mul_right (b+2) (Nat.succ_le_of_lt hj)
  have hi1 := Nat.mul_le_mul_right (b+2) (Nat.succ_le_of_lt hi)
  have ej : (j+1)*(b+2) = j*(b+2)+b+2 := by ring
  have ei : (i+1)*(b+2) = i*(b+2)+b+2 := by ring
  rw [Nat.succ_mul] at hj1 hi1
  have p1 := pr_h2 f _ _ (pr_rows s b f hg (j*(b+2)+b) (i*(b+2)+b) 2 0 i (by omega) (by omega)
    (by omega) (by omega))
  have p2 := pr_h2 f _ _ (pr_rows s b f hg (j*(b+2)+b) (i*(b+2)+b+2) 2 0 (i+1) (by omega) (by omega)
    (by omega) (by omega))
  have p3 := pr_v2 f _ _ (pr_cols s b f hg (j*(b+2)+b) (i*(b+2)+b) 0 2 j (by omega) (by omega)
    (by omega) (by omega))
  have p4 := pr_v2 f _ _ (pr_cols s b f hg (j*(b+2)+b+2) (i*(b+2)+b) 0 2 (j+1) (by omega) (by omega)
    (by omega) (by omega))
  have := cyc_range _ _ _ _ _ _ _ _ p1.1 p1.2 p4.1 p4.2 p2.1 p2.2 p3.1 p3.2
  simp only [wN, R, HX2, VY2]
  exact this

theorem count_lemma {α : Type} [Fintype α] (g : α → ℤ) (p : α → Prop) [DecidablePred p]
    [DecidablePred fun a => g a ≠ 0] (e : ℤ)
    (h0 : ∑ a, g a = 0) (h1 : ∑ a, (if p a then g a else 0) ≤ -6 * e)
    (hr : ∀ a, -6 ≤ g a ∧ g a ≤ 6) :
    2 * e ≤ ((Finset.univ.filter (fun a => g a ≠ 0)).card : ℤ) := by
  have key : ∀ a, g a - 2 * (if p a then g a else 0) ≤ 6 * (if g a ≠ 0 then (1:ℤ) else 0) := by
    intro a
    have := hr a
    by_cases h2 : g a ≠ 0 <;> by_cases h3 : p a
    · rw [if_pos h2, if_pos h3]; omega
    · rw [if_pos h2, if_neg h3]; omega
    · rw [if_neg h2, if_pos h3]; omega
    · rw [if_neg h2, if_neg h3]; omega
  have := Finset.sum_le_sum (fun a (_ : a ∈ Finset.univ) => key a)
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_boole, h0] at this
  linarith

theorem sum_fin (s q : ℕ) (W : ℕ → ℕ → ℤ) :
    ∑ a : Fin s × Fin s, (if a.1.val < q then W a.1.val a.2.val else 0)
      = ∑ j ∈ Finset.range s, if j < q then (∑ i ∈ Finset.range s, W j i) else 0 := by
  rw [Fintype.sum_prod_type, Finset.sum_range]
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : j.val < q
  · simp only [if_pos h]; rw [Finset.sum_range]
  · simp only [if_neg h]; simp

theorem sum_fin_total (s : ℕ) (W : ℕ → ℕ → ℤ) :
    ∑ a : Fin s × Fin s, W a.1.val a.2.val
      = ∑ j ∈ Finset.range s, ∑ i ∈ Finset.range s, W j i := by
  rw [Fintype.sum_prod_type, Finset.sum_range]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_range]

theorem lower (s b : ℕ) (hb : 2 ≤ b) (B T : Finset (Fin s)) (hcard : B.card = T.card)
    (bv tv : ℕ → ℕ) (hB : Def s b B 0 bv) (hT : Def s b T 1 tv) (f : ℕ → ℕ → Fin 3)
    (hg : Good s b f)
    (hbot : ∀ x ≤ s*(b+2)+b, f x 0 = ink (0 + x + bv x))
    (htop : ∀ x ≤ s*(b+2)+b, f x (s*(b+2)+b) = ink (s*(b+2)+b + x + tv x))
    (hleft : ∀ y ≤ s*(b+2)+b, f 0 y = ink y)
    (hright : ∀ y ≤ s*(b+2)+b, f (s*(b+2)+b) y = ink (s*(b+2)+b + y))
    [DecidablePred fun a : Fin s × Fin s => wN b f a.1.val a.2.val ≠ 0] (q : ℕ) (hq : q ≤ s) :
    2 * (pre B q - pre T q)
      ≤ (Finset.univ.filter (fun a : Fin s × Fin s => wN b f a.1.val a.2.val ≠ 0)).card := by
  have hq1 := Nat.mul_le_mul_right (b+2) hq
  have hl : VY f 0 0 (s*(b+2)+b) = ((s*(b+2)+b : ℕ) : ℤ) := by
    apply VY_up; intro i hi
    rw [hleft _ (by omega), hleft _ (by omega)]
    exact st_ink_up _ _ (by omega)
  have hrt : VY f (s*(b+2)+b) 0 (s*(b+2)+b) = ((s*(b+2)+b : ℕ) : ℤ) := by
    apply VY_up; intro i hi
    rw [hright _ (by omega), hright _ (by omega)]
    exact st_ink_up _ _ (by omega)
  have t0 : ∑ a : Fin s × Fin s, wN b f a.1.val a.2.val = 0 := by
    rw [sum_fin_total, ← stokes_total s b f hg]
    unfold R
    simp only [Nat.zero_add]
    rw [row_total s b hb B 0 (by omega) bv hB f 0 0 hbot,
      row_total s b hb T 1 (by omega) tv hT f _ _ htop, hl, hrt, hcard]
    ring
  have t1 : ∑ a : Fin s × Fin s, (if a.1.val < q then wN b f a.1.val a.2.val else 0)
      ≤ -6 * ((pre B q : ℤ) - (pre T q : ℤ)) := by
    rw [sum_fin, ← stokes_cut s b hb f hg q hq]
    unfold R
    simp only [Nat.zero_add]
    rw [row_sum s b hb B 0 (by omega) bv hB f 0 0 hbot q hq,
      row_sum s b hb T 1 (by omega) tv hT f _ _ htop q hq, hl]
    have := VY_le f (q*(b+2)+1) 0 (s*(b+2)+b)
    linarith
  have := count_lemma (fun a : Fin s × Fin s => wN b f a.1.val a.2.val) (fun a => a.1.val < q)
    ((pre B q : ℤ) - (pre T q : ℤ)) t0 t1
    (fun a => by rcases wN_range s b f hg a.1.val a.2.val a.1.isLt a.2.isLt with h | h | h <;> omega)
  omega

def bN {s : ℕ} (A : Finset (Fin s)) (q : ℕ) : Prop := ∃ h : q < s, (⟨q,h⟩ : Fin s) ∈ A

theorem bN_lt {s : ℕ} {A : Finset (Fin s)} {q : ℕ} (h : bN A q) : q < s := by
  obtain ⟨h, _⟩ := h; exact h

theorem bN_iff {s : ℕ} (A : Finset (Fin s)) (P : ℕ → Prop) :
    (∃ j, bN A j ∧ P j) ↔ ∃ j ∈ A, P j.val := by
  constructor
  · rintro ⟨j, ⟨hj, hA⟩, hp⟩; exact ⟨⟨j,hj⟩, hA, hp⟩
  · rintro ⟨j, hA, hp⟩; exact ⟨j.val, ⟨j.isLt, hA⟩, hp⟩

theorem bN_disj {s : ℕ} (B T : Finset (Fin s)) (hd : Disjoint B T) (q : ℕ) :
    bN B q → bN T q → False := by
  rintro ⟨h1, hB⟩ ⟨h2, hT⟩
  exact Finset.disjoint_left.1 hd hB hT

theorem pre_step {s : ℕ} (A : Finset (Fin s)) (q : ℕ) :
    (bN A q ∧ pre A (q+1) = pre A q + 1) ∨ (¬ bN A q ∧ pre A (q+1) = pre A q) := by
  by_cases hq : q < s
  · rw [pre_succ A q hq]
    by_cases h : (⟨q,hq⟩ : Fin s) ∈ A
    · left; exact ⟨⟨hq,h⟩, by rw [if_pos h]⟩
    · right; exact ⟨fun ⟨_, h'⟩ => h h', by rw [if_neg h]; rfl⟩
  · right
    exact ⟨fun ⟨h,_⟩ => hq h, by rw [pre_ge A q (by omega), pre_ge A (q+1) (by omega)]⟩

theorem step3 {s : ℕ} (B T : Finset (Fin s)) (hd : Disjoint B T) (q : ℕ) :
    (bN B q ∧ ¬ bN T q ∧ pre B (q+1) = pre B q + 1 ∧ pre T (q+1) = pre T q) ∨
    (¬ bN B q ∧ bN T q ∧ pre B (q+1) = pre B q ∧ pre T (q+1) = pre T q + 1) ∨
    (¬ bN B q ∧ ¬ bN T q ∧ pre B (q+1) = pre B q ∧ pre T (q+1) = pre T q) := by
  rcases pre_step B q with ⟨h1, e1⟩ | ⟨h1, e1⟩ <;> rcases pre_step T q with ⟨h2, e2⟩ | ⟨h2, e2⟩
  · exact absurd h2 (fun h => bN_disj B T hd q h1 h)
  · exact Or.inl ⟨h1, h2, e1, e2⟩
  · exact Or.inr (Or.inl ⟨h1, h2, e1, e2⟩)
  · exact Or.inr (Or.inr ⟨h1, h2, e1, e2⟩)

def E {s : ℕ} (B T : Finset (Fin s)) (q : ℕ) : ℤ := (pre B q : ℤ) - (pre T q : ℤ)

def Mx {s : ℕ} (B T : Finset (Fin s)) : ℕ → ℤ
  | 0 => 0
  | q+1 => max (Mx B T q) (E B T (q+1))

def Sf {s : ℕ} (B T : Finset (Fin s)) : ℕ → ℕ → ℤ
  | 0, q => E B T q
  | k+1, q => max (E B T q) (Sf B T k (q+1))

def Sx {s : ℕ} (B T : Finset (Fin s)) (q : ℕ) : ℤ := Sf B T (s - q) q

def UB {s : ℕ} (B T : Finset (Fin s)) (q : ℕ) : Prop := bN B q ∧ E B T q = Mx B T q

def UT {s : ℕ} (B T : Finset (Fin s)) (q : ℕ) : Prop := bN T q ∧ E B T (q+1) = Sx B T (q+1)

def PB {s : ℕ} (B T : Finset (Fin s)) (q : ℕ) : ℤ := (pre B q : ℤ) - Mx B T q

def PT {s : ℕ} (B T : Finset (Fin s)) (q : ℕ) : ℤ := (pre T q : ℤ) - Sx B T 0 + Sx B T q

theorem E_zero {s : ℕ} (B T : Finset (Fin s)) : E B T 0 = 0 := by simp [E, pre_zero]

theorem E_ge {s : ℕ} (B T : Finset (Fin s)) (hc : B.card = T.card) (q : ℕ) (hq : s ≤ q) :
    E B T q = 0 := by
  unfold E; rw [pre_ge B q hq, pre_ge T q hq, hc]; simp

theorem M_zero {s : ℕ} (B T : Finset (Fin s)) : Mx B T 0 = 0 := rfl

theorem M_succ {s : ℕ} (B T : Finset (Fin s)) (q : ℕ) :
    Mx B T (q+1) = max (Mx B T q) (E B T (q+1)) := rfl

theorem M_ge {s : ℕ} (B T : Finset (Fin s)) (q : ℕ) : E B T q ≤ Mx B T q := by
  cases q with
  | zero => rw [E_zero, M_zero]
  | succ q => exact le_max_right _ _

theorem M_nonneg {s : ℕ} (B T : Finset (Fin s)) (q : ℕ) : 0 ≤ Mx B T q := by
  induction q with
  | zero => exact le_refl _
  | succ q ih => exact le_trans ih (le_max_left _ _)

theorem S_lt {s : ℕ} (B T : Finset (Fin s)) (q : ℕ) (hq : q < s) :
    Sx B T q = max (E B T q) (Sx B T (q+1)) := by
  unfold Sx
  have : s - q = (s - (q+1)) + 1 := by omega
  rw [this]; rfl

theorem S_ge {s : ℕ} (B T : Finset (Fin s)) (hc : B.card = T.card) (q : ℕ) (hq : s ≤ q) :
    Sx B T q = 0 := by
  unfold Sx
  have : s - q = 0 := by omega
  rw [this]
  exact E_ge B T hc q hq

theorem S_E {s : ℕ} (B T : Finset (Fin s)) (hc : B.card = T.card) (q : ℕ) :
    E B T q ≤ Sx B T q := by
  rcases Nat.lt_or_ge q s with h | h
  · rw [S_lt B T q h]; exact le_max_left _ _
  · rw [S_ge B T hc q h, E_ge B T hc q h]

theorem MS {s : ℕ} (B T : Finset (Fin s)) (hc : B.card = T.card) :
    ∀ q ≤ s, max (Mx B T q) (Sx B T q) = Sx B T 0 := by
  intro q
  induction q with
  | zero =>
    intro _
    have := S_E B T hc 0
    rw [E_zero] at this
    rw [M_zero]; exact max_eq_right this
  | succ q ih =>
    intro hq
    have i := ih (by omega)
    have a := S_lt B T q (by omega)
    have b := M_succ B T q
    have c := S_E B T hc (q+1)
    have d := M_ge B T q
    omega

theorem M_big {s : ℕ} (B T : Finset (Fin s)) (hc : B.card = T.card) :
    ∀ q, s ≤ q → Mx B T q = Mx B T s := by
  intro q hq
  induction q, hq using Nat.le_induction with
  | base => rfl
  | succ q hq ih =>
    rw [M_succ, E_ge B T hc (q+1) (by omega), ih]
    exact max_eq_left (M_nonneg B T s)

theorem PB_step {s : ℕ} (B T : Finset (Fin s)) (hd : Disjoint B T) (q : ℕ) :
    (bN B q ∧ ¬UB B T q ∧ PB B T (q+1) = PB B T q + 1) ∨
    ((¬bN B q ∨ UB B T q) ∧ PB B T (q+1) = PB B T q) := by
  have h2 := M_ge B T q
  have h3 := M_succ B T q
  simp only [PB, UB, E] at *
  rcases step3 B T hd q with ⟨a1, a2, e1, e2⟩ | ⟨a1, a2, e1, e2⟩ | ⟨a1, a2, e1, e2⟩
  · by_cases he : (pre B q : ℤ) - (pre T q : ℤ) = Mx B T q
    · right; exact ⟨Or.inr ⟨a1, he⟩, by omega⟩
    · left; exact ⟨a1, fun h => he h.2, by omega⟩
  · right; exact ⟨Or.inl a1, by omega⟩
  · right; exact ⟨Or.inl a1, by omega⟩

theorem M_step {s : ℕ} (B T : Finset (Fin s)) (hd : Disjoint B T) (q : ℕ) :
    (UB B T q ∧ Mx B T (q+1) = Mx B T q + 1) ∨ (¬UB B T q ∧ Mx B T (q+1) = Mx B T q) := by
  have h2 := M_ge B T q
  have h3 := M_succ B T q
  simp only [UB, E] at *
  rcases step3 B T hd q with ⟨a1, a2, e1, e2⟩ | ⟨a1, a2, e1, e2⟩ | ⟨a1, a2, e1, e2⟩
  · by_cases he : (pre B q : ℤ) - (pre T q : ℤ) = Mx B T q
    · left; exact ⟨⟨a1, he⟩, by omega⟩
    · right; exact ⟨fun h => he h.2, by omega⟩
  · right; exact ⟨fun h => a1 h.1, by omega⟩
  · right; exact ⟨fun h => a1 h.1, by omega⟩

theorem S_alt {s : ℕ} (B T : Finset (Fin s)) (hc : B.card = T.card) (q : ℕ) :
    Sx B T q = max (E B T q) (Sx B T (q+1)) ∨ (s ≤ q ∧ Sx B T q = 0 ∧ Sx B T (q+1) = 0) := by
  rcases Nat.lt_or_ge q s with h | h
  · exact Or.inl (S_lt B T q h)
  · exact Or.inr ⟨h, S_ge B T hc q h, S_ge B T hc (q+1) (by omega)⟩

theorem PT_step {s : ℕ} (B T : Finset (Fin s)) (hd : Disjoint B T) (hc : B.card = T.card)
    (q : ℕ) :
    (bN T q ∧ ¬UT B T q ∧ PT B T (q+1) = PT B T q + 1) ∨
    ((¬bN T q ∨ UT B T q) ∧ PT B T (q+1) = PT B T q) := by
  have c := S_E B T hc (q+1)
  have a := S_alt B T hc q
  simp only [PT, UT, E] at *
  rcases step3 B T hd q with ⟨a1, a2, e1, e2⟩ | ⟨a1, a2, e1, e2⟩ | ⟨a1, a2, e1, e2⟩
  · right; exact ⟨Or.inl a2, by rcases a with a | ⟨_, a, a'⟩ <;> omega⟩
  · have hq := bN_lt a2
    rcases a with a | ⟨h, _⟩
    · by_cases he : (pre B (q+1) : ℤ) - (pre T (q+1) : ℤ) = Sx B T (q+1)
      · right; exact ⟨Or.inr ⟨a2, he⟩, by omega⟩
      · left; exact ⟨a2, fun h => he h.2, by omega⟩
    · omega
  · right; exact ⟨Or.inl a2, by rcases a with a | ⟨_, a, a'⟩ <;> omega⟩

theorem S_step {s : ℕ} (B T : Finset (Fin s)) (hd : Disjoint B T) (hc : B.card = T.card)
    (q : ℕ) :
    (UT B T q ∧ Sx B T q = Sx B T (q+1) + 1) ∨ (¬UT B T q ∧ Sx B T q = Sx B T (q+1)) := by
  have c := S_E B T hc (q+1)
  have a := S_alt B T hc q
  simp only [UT, E] at *
  rcases step3 B T hd q with ⟨a1, a2, e1, e2⟩ | ⟨a1, a2, e1, e2⟩ | ⟨a1, a2, e1, e2⟩
  · right; exact ⟨fun h => a2 h.1, by rcases a with a | ⟨_, a, a'⟩ <;> omega⟩
  · have hq := bN_lt a2
    rcases a with a | ⟨h, _⟩
    · by_cases he : (pre B (q+1) : ℤ) - (pre T (q+1) : ℤ) = Sx B T (q+1)
      · left; exact ⟨⟨a2, he⟩, by omega⟩
      · right; exact ⟨fun h => he h.2, by omega⟩
    · omega
  · right; exact ⟨fun h => a2 h.1, by rcases a with a | ⟨_, a, a'⟩ <;> omega⟩

theorem PBT_big {s : ℕ} (B T : Finset (Fin s)) (hc : B.card = T.card) (q : ℕ) (hq : s ≤ q) :
    PB B T q = PT B T q := by
  have m := MS B T hc s le_rfl
  have z := S_ge B T hc s le_rfl
  have n := M_nonneg B T s
  unfold PB PT
  rw [M_big B T hc q hq, S_ge B T hc q hq, pre_ge B q hq, pre_ge T q hq, hc]
  omega

theorem PB_le_PT {s : ℕ} (B T : Finset (Fin s)) (hc : B.card = T.card) (q : ℕ) :
    PB B T q ≤ PT B T q := by
  rcases Nat.lt_or_ge q s with h | h
  · have m := MS B T hc q (by omega)
    have a := M_ge B T q
    have c := S_E B T hc q
    unfold PB PT
    unfold E at a c
    omega
  · exact le_of_eq (PBT_big B T hc q h)

theorem U_eq {s : ℕ} (B T : Finset (Fin s)) (hd : Disjoint B T) (hc : B.card = T.card) (q : ℕ)
    (h : UB B T q ∨ UT B T q) : PB B T q = PT B T q := by
  rcases h with ⟨hb, he⟩ | ⟨ht, he⟩
  · have hq := bN_lt hb
    have m := MS B T hc q (by omega)
    have a := S_lt B T q hq
    have c := S_E B T hc (q+1)
    rcases step3 B T hd q with ⟨a1, a2, e1, e2⟩ | ⟨a1, a2, e1, e2⟩ | ⟨a1, a2, e1, e2⟩
    · simp only [PB, PT, E] at *; omega
    · exact absurd hb a1
    · exact absurd hb a1
  · have hq := bN_lt ht
    have m := MS B T hc q (by omega)
    have a := S_lt B T q hq
    have d := M_ge B T q
    rcases step3 B T hd q with ⟨a1, a2, e1, e2⟩ | ⟨a1, a2, e1, e2⟩ | ⟨a1, a2, e1, e2⟩
    · exact absurd ht a2
    · simp only [PB, PT, E] at *; omega
    · exact absurd ht a2

theorem PB_zero {s : ℕ} (B T : Finset (Fin s)) : PB B T 0 = 0 := by
  unfold PB; rw [pre_zero, M_zero]; simp

theorem PT_zero {s : ℕ} (B T : Finset (Fin s)) : PT B T 0 = 0 := by
  unfold PT; rw [pre_zero]; simp

theorem PB_mono1 {s : ℕ} (B T : Finset (Fin s)) (hd : Disjoint B T) (q : ℕ) :
    PB B T q ≤ PB B T (q+1) ∧ PB B T (q+1) ≤ PB B T q + 1 := by
  rcases PB_step B T hd q with ⟨_, _, e⟩ | ⟨_, e⟩ <;> omega

theorem PT_mono1 {s : ℕ} (B T : Finset (Fin s)) (hd : Disjoint B T) (hc : B.card = T.card)
    (q : ℕ) : PT B T q ≤ PT B T (q+1) ∧ PT B T (q+1) ≤ PT B T q + 1 := by
  rcases PT_step B T hd hc q with ⟨_, _, e⟩ | ⟨_, e⟩ <;> omega

theorem mono_of (P : ℕ → ℤ) (h : ∀ q, P q ≤ P (q+1) ∧ P (q+1) ≤ P q + 1) (a a' : ℕ)
    (ha : a ≤ a') : P a ≤ P a' :=
  monotone_nat_of_le_succ (fun q => (h q).1) ha

theorem step_of (P : ℕ → ℤ) (h : ∀ q, P q ≤ P (q+1) ∧ P (q+1) ≤ P q + 1) (a a' : ℕ)
    (ha : a' ≤ a + 1) : P a' ≤ P a + 1 := by
  rcases Nat.lt_or_ge a a' with h1 | h1
  · have : a' = a + 1 := by omega
    rw [this]; exact (h a).2
  · have := mono_of P h a' a h1; omega

theorem PT_big {s : ℕ} (B T : Finset (Fin s)) (hd : Disjoint B T) (hc : B.card = T.card) :
    ∀ q, s ≤ q → PT B T q = PT B T s := by
  intro q hq
  induction q, hq using Nat.le_induction with
  | base => rfl
  | succ q hq ih =>
    rcases PT_step B T hd hc q with ⟨h, _, _⟩ | ⟨_, e⟩
    · have := bN_lt h; omega
    · rw [e, ih]

theorem mem_filter_g {α : Type} {p : α → Prop} {d : DecidablePred p} {S : Finset α} {a : α} :
    a ∈ @Finset.filter α p d S ↔ a ∈ S ∧ p a := Finset.mem_filter

theorem card_filter_int {ι : Type} (S : Finset ι) (p : ι → Prop) {d : DecidablePred p} (g : ι → ℤ)
    (h : ∀ i (inst : Decidable (p i)), @ite ℤ (p i) inst 1 0 = g i) :
    ((@Finset.filter ι p d S).card : ℤ) = ∑ i ∈ S, g i := by
  rw [← Finset.sum_boole]
  exact Finset.sum_congr rfl (fun i _ => h i _)

noncomputable def Uset {s : ℕ} (B T : Finset (Fin s)) : Finset ℕ :=
  @Finset.filter ℕ (fun q => UB B T q ∨ UT B T q) (fun _ => Classical.propDecidable _)
    (Finset.range s)

theorem mem_U {s : ℕ} (B T : Finset (Fin s)) (q : ℕ) :
    q ∈ Uset B T ↔ (UB B T q ∨ UT B T q) := by
  unfold Uset
  rw [mem_filter_g, Finset.mem_range]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨?_, h⟩
    rcases h with h | h
    · exact bN_lt h.1
    · exact bN_lt h.1

theorem card_U {s : ℕ} (B T : Finset (Fin s)) (hd : Disjoint B T) (hc : B.card = T.card) :
    ((Uset B T).card : ℤ) = 2 * Sx B T 0 := by
  unfold Uset
  have key : ∀ q (inst : Decidable (UB B T q ∨ UT B T q)), (@ite ℤ _ inst 1 0)
      = (Mx B T (q+1) - Mx B T q) + (Sx B T q - Sx B T (q+1)) := by
    intro q inst
    rcases M_step B T hd q with ⟨u1, e1⟩ | ⟨u1, e1⟩ <;>
      rcases S_step B T hd hc q with ⟨u2, e2⟩ | ⟨u2, e2⟩
    · exact absurd u2.1 (fun h => bN_disj B T hd q u1.1 h)
    · rw [if_pos (Or.inl u1)]; omega
    · rw [if_pos (Or.inr u2)]; omega
    · rw [if_neg (by rintro (h|h) <;> contradiction)]; omega
  rw [card_filter_int _ _ _ key, Finset.sum_add_distrib, Finset.sum_range_sub,
    Finset.sum_range_sub']
  have m := MS B T hc s le_rfl
  have z := S_ge B T hc s le_rfl
  have n := M_nonneg B T s
  rw [M_zero]
  omega

theorem M_ub {s : ℕ} (B T : Finset (Fin s)) : ∀ q, ∀ q' ≤ q, E B T q' ≤ Mx B T q := by
  intro q
  induction q with
  | zero => intro q' hq'; have : q' = 0 := by omega
            rw [this]; exact M_ge B T 0
  | succ q ih =>
    intro q' hq'
    rcases Nat.lt_or_ge q' (q+1) with h | h
    · exact le_trans (ih q' (by omega)) (le_max_left _ _)
    · have : q' = q + 1 := by omega
      rw [this]; exact M_ge B T (q+1)

theorem M_attain {s : ℕ} (B T : Finset (Fin s)) : ∀ q, ∃ q' ≤ q, Mx B T q = E B T q' := by
  intro q
  induction q with
  | zero => exact ⟨0, le_refl _, by rw [E_zero, M_zero]⟩
  | succ q ih =>
    obtain ⟨q', hq', e⟩ := ih
    rcases le_total (Mx B T q) (E B T (q+1)) with h | h
    · exact ⟨q+1, le_refl _, by rw [M_succ]; exact max_eq_right h⟩
    · exact ⟨q', by omega, by rw [M_succ, max_eq_left h, e]⟩

theorem d_eq {s : ℕ} (B T : Finset (Fin s)) (hc : B.card = T.card) :
    (((Finset.range (s+1)).sup (fun q => pre B q - pre T q) : ℕ) : ℤ) = Sx B T 0 := by
  have m := MS B T hc s le_rfl
  have z := S_ge B T hc s le_rfl
  have n := M_nonneg B T s
  have e : Sx B T 0 = Mx B T s := by omega
  rw [e]
  apply le_antisymm
  · have : (Finset.range (s+1)).sup (fun q => pre B q - pre T q) ≤ (Mx B T s).toNat := by
      apply Finset.sup_le
      intro q hq
      have := M_ub B T s q (by have := Finset.mem_range.1 hq; omega)
      unfold E at this
      omega
    omega
  · obtain ⟨q', hq', e'⟩ := M_attain B T s
    have : pre B q' - pre T q' ≤ (Finset.range (s+1)).sup (fun q => pre B q - pre T q) :=
      Finset.le_sup (f := fun q => pre B q - pre T q)
        (Finset.mem_range.2 (by omega : q' < s+1))
    rw [e']; unfold E; omega

theorem div_of (w u q : ℕ) (h1 : q*w ≤ u) (h2 : u < q*w + w) : u / w = q := by
  apply Nat.div_eq_of_lt_le h1
  rw [Nat.succ_mul]; exact h2

theorem div_step3 (b a a' : ℕ) (hb : 2 ≤ b) (h : a' ≤ a + 3) : a' / (b+2) ≤ a / (b+2) + 1 := by
  have h1 : a' / (b+2) ≤ (a + (b+2)) / (b+2) := Nat.div_le_div_right (by omega)
  rw [Nat.add_div_right a (by omega : 0 < b+2)] at h1
  exact h1

def nn {s : ℕ} (b : ℕ) (B T : Finset (Fin s)) (x y : ℕ) : ℤ :=
  min (PT B T ((x+1)/(b+2))) (PB B T ((x+y)/(b+2)))

def Lm {s : ℕ} (b : ℕ) (B T : Finset (Fin s)) (y g : ℕ) : Prop := nn b B T g y < nn b B T (g+1) y

section nnsec
variable {s : ℕ} (b : ℕ) (hb : 2 ≤ b) (B T : Finset (Fin s)) (hd : Disjoint B T)
  (hc : B.card = T.card)
include hb hd hc

theorem nn_y (x y : ℕ) : nn b B T x y ≤ nn b B T x (y+1) := by
  have := mono_of (PB B T) (PB_mono1 B T hd) ((x+y)/(b+2)) ((x+(y+1))/(b+2))
    (Nat.div_le_div_right (by omega))
  unfold nn; omega

theorem nn_xy (x y : ℕ) : nn b B T x (y+1) ≤ nn b B T (x+1) y := by
  have h1 := mono_of (PT B T) (PT_mono1 B T hd hc) ((x+1)/(b+2)) ((x+1+1)/(b+2))
    (Nat.div_le_div_right (by omega))
  have e : x + (y+1) = x + 1 + y := by omega
  unfold nn; rw [e]; omega

theorem nn_x (x y : ℕ) : nn b B T x y ≤ nn b B T (x+1) y :=
  le_trans (nn_y b hb B T hd hc x y) (nn_xy b hb B T hd hc x y)

theorem nn_3 (x y x' y' : ℕ) (h1 : x' ≤ x + 3) (h2 : x' + y' ≤ x + y + 3) :
    nn b B T x' y' ≤ nn b B T x y + 1 := by
  have a := step_of (PT B T) (PT_mono1 B T hd hc) ((x+1)/(b+2)) ((x'+1)/(b+2))
    (div_step3 b _ _ hb (by omega))
  have c := step_of (PB B T) (PB_mono1 B T hd) ((x+y)/(b+2)) ((x'+y')/(b+2))
    (div_step3 b _ _ hb (by omega))
  unfold nn; omega

theorem nn_zero (y : ℕ) : nn b B T 0 y = 0 := by
  have e : (0+1)/(b+2) = 0 := Nat.div_eq_of_lt (by omega)
  have := mono_of (PB B T) (PB_mono1 B T hd) 0 ((0+y)/(b+2)) (Nat.zero_le _)
  have z := PB_zero B T
  unfold nn; rw [e, PT_zero]; omega

theorem nn_one_le (y : ℕ) : nn b B T 1 y ≤ 0 := by
  have e : (1+1)/(b+2) = 0 := Nat.div_eq_of_lt (by omega)
  unfold nn; rw [e, PT_zero]; exact min_le_left _ _

theorem Lm_V1 (x y : ℕ) (h : Lm b B T y x) :
    Lm b B T (y+1) x ∨ ∃ g, g + 1 = x ∧ Lm b B T (y+1) g := by
  unfold Lm at *
  have a := nn_y b hb B T hd hc (x+1) y
  by_cases h' : nn b B T x (y+1) < nn b B T (x+1) (y+1)
  · exact Or.inl h'
  · right
    rcases x with _ | x
    · have z1 := nn_zero b hb B T hd hc y
      have z2 := nn_zero b hb B T hd hc (y+1)
      omega
    · refine ⟨x, rfl, ?_⟩
      have c := nn_xy b hb B T hd hc x y
      omega

theorem Lm_V3 (g y : ℕ) (h : Lm b B T (y+1) g) :
    Lm b B T y g ∨ Lm b B T y (g+1) := by
  unfold Lm at *
  have a : nn b B T (g+1) (y+1) ≤ nn b B T (g+1+1) y := nn_xy b hb B T hd hc (g+1) y
  have c := nn_y b hb B T hd hc g y
  by_cases h' : nn b B T (g+1) y < nn b B T (g+1+1) y
  · exact Or.inr h'
  · left; omega

theorem Lm_sep (g y : ℕ) (h : Lm b B T y g) : ¬ Lm b B T y (g+1) ∧ ¬ Lm b B T y (g+2) := by
  unfold Lm at *
  have a := nn_3 b hb B T hd hc g y (g+3) y (by omega) (by omega)
  have c1 : nn b B T (g+1) y ≤ nn b B T (g+2) y := nn_x b hb B T hd hc (g+1) y
  have c2 : nn b B T (g+2) y ≤ nn b B T (g+3) y := nn_x b hb B T hd hc (g+2) y
  constructor
  · intro h1
    have h1' : nn b B T (g+1) y < nn b B T (g+2) y := h1
    omega
  · intro h1
    have h1' : nn b B T (g+2) y < nn b B T (g+3) y := h1
    omega

theorem Lm_V2 (g y : ℕ) (h : Lm b B T y g) : ¬ Lm b B T (y+1) (g+1) := by
  unfold Lm at *
  intro h1
  have h1' : nn b B T (g+1) (y+1) < nn b B T (g+2) (y+1) := h1
  have a := nn_3 b hb B T hd hc g y (g+2) (y+1) (by omega) (by omega)
  have c := nn_y b hb B T hd hc (g+1) y
  omega

theorem nn_win (j : ℕ) (hU : UB B T j ∨ UT B T j) (x y : ℕ) (h1 : j*(b+2)+b+1 ≤ x + 3)
    (h2 : x ≤ j*(b+2)+b+1+3) : nn b B T x y = PT B T j := by
  have hPT : PT B T (j+1) = PT B T j := by
    rcases PT_step B T hd hc j with ⟨h, hn, _⟩ | ⟨_, e⟩
    · rcases hU with hU | hU
      · exact absurd h (fun h => bN_disj B T hd j hU.1 h)
      · exact absurd hU hn
    · exact e
  have e1 : (x+1)/(b+2) = j ∨ (x+1)/(b+2) = j+1 := by
    rcases Nat.lt_or_ge (x+1) (j*(b+2)+(b+2)) with h | h
    · left; exact div_of _ _ _ (by omega) h
    · right; exact div_of _ _ _ (by rw [Nat.succ_mul]; omega) (by rw [Nat.succ_mul]; omega)
  have e2 : j ≤ (x+y)/(b+2) := (Nat.le_div_iff_mul_le (by omega)).2 (by omega)
  have h3 := mono_of (PB B T) (PB_mono1 B T hd) j _ e2
  have h4 := U_eq B T hd hc j hU
  unfold nn
  rcases e1 with e | e <;> rw [e] <;> omega

theorem Lm_win (j : ℕ) (hU : UB B T j ∨ UT B T j) (g y : ℕ) (h1 : j*(b+2)+b+1 ≤ g + 3)
    (h2 : g ≤ j*(b+2)+b+1+2) : ¬ Lm b B T y g := by
  unfold Lm
  rw [nn_win b hb B T hd hc j hU g y h1 (by omega),
    nn_win b hb B T hd hc j hU (g+1) y (by omega) (by omega)]
  exact lt_irrefl _

theorem PT_le_s (a : ℕ) : PT B T a ≤ PT B T s := by
  rcases Nat.lt_or_ge a s with h | h
  · exact mono_of (PT B T) (PT_mono1 B T hd hc) a s (by omega)
  · exact le_of_eq (PT_big B T hd hc a h)

theorem nn_row0 (x : ℕ) : nn b B T x 0 = PB B T (x/(b+2)) := by
  have a := PB_le_PT B T hc (x/(b+2))
  have c := mono_of (PT B T) (PT_mono1 B T hd hc) (x/(b+2)) ((x+1)/(b+2))
    (Nat.div_le_div_right (by omega))
  unfold nn
  rw [Nat.add_zero]
  exact min_eq_right (le_trans a c)

theorem nn_rowD (x y : ℕ) (hy : s*(b+2) ≤ x + y) : nn b B T x y = PT B T ((x+1)/(b+2)) := by
  have e2 : s ≤ (x+y)/(b+2) := (Nat.le_div_iff_mul_le (by omega)).2 hy
  have a := PBT_big B T hc _ e2
  have c := PT_big B T hd hc _ e2
  have d := PT_le_s b hb B T hd hc ((x+1)/(b+2))
  unfold nn
  rw [a, c]
  exact min_eq_left d

end nnsec

theorem jump_iff (b : ℕ) (P : ℕ → ℤ) (fl : ℕ → Prop)
    (hst : ∀ q, (fl q ∧ P (q+1) = P q + 1) ∨ (¬fl q ∧ P (q+1) = P q)) (u : ℕ) :
    P (u/(b+2)) < P ((u+1)/(b+2)) ↔ ∃ j, fl j ∧ u = j*(b+2)+b+1 := by
  constructor
  · intro h
    have hm : (u/(b+2))*(b+2) + u % (b+2) = u := by
      rw [Nat.mul_comm]; exact Nat.div_add_mod u (b+2)
    have hlt := Nat.mod_lt u (show 0 < b+2 by omega)
    generalize u / (b+2) = q at hm h
    by_cases hr1 : u % (b+2) = b+1
    · have e : (u+1)/(b+2) = q+1 :=
        div_of _ _ _ (by rw [Nat.succ_mul]; omega) (by rw [Nat.succ_mul]; omega)
      rw [e] at h
      rcases hst q with ⟨f, _⟩ | ⟨_, e'⟩
      · exact ⟨q, f, by omega⟩
      · omega
    · have e : (u+1)/(b+2) = q := div_of _ _ _ (by omega) (by omega)
      rw [e] at h; omega
  · rintro ⟨j, f, rfl⟩
    rw [div_of (b+2) (j*(b+2)+b+1) j (by omega) (by omega),
      div_of (b+2) (j*(b+2)+b+1+1) (j+1) (by rw [Nat.succ_mul]; omega)
        (by rw [Nat.succ_mul]; omega)]
    rcases hst j with ⟨_, e⟩ | ⟨nf, _⟩
    · omega
    · exact absurd f nf

theorem Lm_row0 {s : ℕ} (b : ℕ) (hb : 2 ≤ b) (B T : Finset (Fin s)) (hd : Disjoint B T)
    (hc : B.card = T.card) (g : ℕ) :
    Lm b B T 0 g ↔ ∃ j, (bN B j ∧ ¬UB B T j) ∧ g = j*(b+2)+b+1 := by
  unfold Lm
  rw [nn_row0 b hb B T hd hc, nn_row0 b hb B T hd hc]
  apply jump_iff
  intro q
  rcases PB_step B T hd q with ⟨a, n, e⟩ | ⟨h, e⟩
  · exact Or.inl ⟨⟨a, n⟩, e⟩
  · exact Or.inr ⟨fun ⟨a, n⟩ => h.elim (fun h => h a) (fun h => n h), e⟩

theorem Lm_rowD {s : ℕ} (b : ℕ) (hb : 2 ≤ b) (B T : Finset (Fin s)) (hd : Disjoint B T)
    (hc : B.card = T.card) (g y : ℕ) (hy : s*(b+2) ≤ y) :
    Lm b B T y g ↔ ∃ j, (bN T j ∧ ¬UT B T j) ∧ g + 1 = j*(b+2)+b+1 := by
  unfold Lm
  rw [nn_rowD b hb B T hd hc g y (by omega), nn_rowD b hb B T hd hc (g+1) y (by omega)]
  apply jump_iff
  intro q
  rcases PT_step B T hd hc q with ⟨a, n, e⟩ | ⟨h, e⟩
  · exact Or.inl ⟨⟨a, n⟩, e⟩
  · exact Or.inr ⟨fun ⟨a, n⟩ => h.elim (fun h => h a) (fun h => n h), e⟩

def LL {s : ℕ} (b : ℕ) (B T : Finset (Fin s)) (ρ : ℕ → ℕ) (y g : ℕ) : Prop :=
  Lm b B T y g ∨ (∃ j, UB B T j ∧ g = j*(b+2)+b+1 ∧ y < ρ j*(b+2)+b+1) ∨
    (∃ j, UT B T j ∧ g + 1 = j*(b+2)+b+1 ∧ ρ j*(b+2)+b+1 < y)

def UL {s : ℕ} (b : ℕ) (B T : Finset (Fin s)) (j g : ℕ) : Prop :=
  (UB B T j ∧ g = j*(b+2)+b+1) ∨ (UT B T j ∧ g + 1 = j*(b+2)+b+1)

theorem col_gap (b j j' : ℕ) (h : j < j') : j*(b+2)+b+2 ≤ j'*(b+2) := by
  have := Nat.mul_le_mul_right (b+2) (Nat.succ_le_of_lt h)
  rw [Nat.succ_mul] at this; omega

theorem LL_cases {s : ℕ} (b : ℕ) (B T : Finset (Fin s)) (ρ : ℕ → ℕ) (y g : ℕ)
    (h : LL b B T ρ y g) : Lm b B T y g ∨ ∃ j, UL b B T j g := by
  rcases h with h | ⟨j, h1, h2, _⟩ | ⟨j, h1, h2, _⟩
  · exact Or.inl h
  · exact Or.inr ⟨j, Or.inl ⟨h1, h2⟩⟩
  · exact Or.inr ⟨j, Or.inr ⟨h1, h2⟩⟩

theorem UL_far {s : ℕ} (b : ℕ) (hb : 2 ≤ b) (B T : Finset (Fin s)) (hd : Disjoint B T)
    (j j' g g' : ℕ) (h : UL b B T j g) (h' : UL b B T j' g') (h1 : g < g') (h2 : g' ≤ g + 2) :
    False := by
  rcases Nat.lt_trichotomy j j' with hj | hj | hj
  · have := col_gap b j j' hj
    rcases h with ⟨_, e⟩ | ⟨_, e⟩ <;> rcases h' with ⟨_, e'⟩ | ⟨_, e'⟩ <;> omega
  · subst hj
    rcases h with ⟨u, e⟩ | ⟨u, e⟩ <;> rcases h' with ⟨u', e'⟩ | ⟨u', e'⟩
    · omega
    · omega
    · exact bN_disj B T hd j u'.1 u.1
    · omega
  · have := col_gap b j' j hj
    rcases h with ⟨_, e⟩ | ⟨_, e⟩ <;> rcases h' with ⟨_, e'⟩ | ⟨_, e'⟩ <;> omega

theorem UL_Lm {s : ℕ} (b : ℕ) (hb : 2 ≤ b) (B T : Finset (Fin s)) (hd : Disjoint B T)
    (hc : B.card = T.card) (j g g' y : ℕ) (h : UL b B T j g) (h1 : g ≤ g' + 2) (h2 : g' ≤ g + 2) :
    ¬ Lm b B T y g' := by
  rcases h with ⟨u, e⟩ | ⟨u, e⟩
  · exact Lm_win b hb B T hd hc j (Or.inl u) g' y (by omega) (by omega)
  · exact Lm_win b hb B T hd hc j (Or.inr u) g' y (by omega) (by omega)

theorem LL_sep {s : ℕ} (b : ℕ) (hb : 2 ≤ b) (B T : Finset (Fin s)) (hd : Disjoint B T)
    (hc : B.card = T.card) (ρ : ℕ → ℕ) (y g : ℕ) (h : LL b B T ρ y g) :
    ¬ LL b B T ρ y (g+1) ∧ ¬ LL b B T ρ y (g+2) := by
  rcases LL_cases b B T ρ y g h with h | ⟨j, h⟩
  · constructor
    · intro h'
      rcases LL_cases b B T ρ y _ h' with h' | ⟨j', h'⟩
      · exact (Lm_sep b hb B T hd hc g y h).1 h'
      · exact UL_Lm b hb B T hd hc j' (g+1) g y h' (by omega) (by omega) h
    · intro h'
      rcases LL_cases b B T ρ y _ h' with h' | ⟨j', h'⟩
      · exact (Lm_sep b hb B T hd hc g y h).2 h'
      · exact UL_Lm b hb B T hd hc j' (g+2) g y h' (by omega) (by omega) h
  · constructor
    · intro h'
      rcases LL_cases b B T ρ y _ h' with h' | ⟨j', h'⟩
      · exact UL_Lm b hb B T hd hc j g (g+1) y h (by omega) (by omega) h'
      · exact UL_far b hb B T hd j j' g (g+1) h h' (by omega) (by omega)
    · intro h'
      rcases LL_cases b B T ρ y _ h' with h' | ⟨j', h'⟩
      · exact UL_Lm b hb B T hd hc j g (g+2) y h (by omega) (by omega) h'
      · exact UL_far b hb B T hd j j' g (g+2) h h' (by omega) (by omega)

theorem LL_V2 {s : ℕ} (b : ℕ) (hb : 2 ≤ b) (B T : Finset (Fin s)) (hd : Disjoint B T)
    (hc : B.card = T.card) (ρ : ℕ → ℕ) (y g : ℕ) (h : LL b B T ρ y g) :
    ¬ LL b B T ρ (y+1) (g+1) := by
  intro h'
  rcases LL_cases b B T ρ y g h with h | ⟨j, h⟩ <;>
    rcases LL_cases b B T ρ _ _ h' with h' | ⟨j', h'⟩
  · exact Lm_V2 b hb B T hd hc g y h h'
  · exact UL_Lm b hb B T hd hc j' (g+1) g y h' (by omega) (by omega) h
  · exact UL_Lm b hb B T hd hc j g (g+1) (y+1) h (by omega) (by omega) h'
  · exact UL_far b hb B T hd j j' g (g+1) h h' (by omega) (by omega)

theorem LL_V1 {s : ℕ} (b : ℕ) (hb : 2 ≤ b) (B T : Finset (Fin s)) (hd : Disjoint B T)
    (hc : B.card = T.card) (ρ : ℕ → ℕ) (y x : ℕ) (h : LL b B T ρ y x)
    (hn : ¬ ∃ j, UB B T j ∧ x = j*(b+2)+b+1 ∧ y + 1 = ρ j*(b+2)+b+1) :
    LL b B T ρ (y+1) x ∨ ∃ g, g + 1 = x ∧ LL b B T ρ (y+1) g := by
  rcases h with h | ⟨j, h1, h2, h3⟩ | ⟨j, h1, h2, h3⟩
  · rcases Lm_V1 b hb B T hd hc x y h with h | ⟨g, hg, h⟩
    · exact Or.inl (Or.inl h)
    · exact Or.inr ⟨g, hg, Or.inl h⟩
  · by_cases h4 : y + 1 < ρ j*(b+2)+b+1
    · exact Or.inl (Or.inr (Or.inl ⟨j, h1, h2, h4⟩))
    · exact absurd ⟨j, h1, h2, by omega⟩ hn
  · exact Or.inl (Or.inr (Or.inr ⟨j, h1, h2, by omega⟩))

theorem LL_V3 {s : ℕ} (b : ℕ) (hb : 2 ≤ b) (B T : Finset (Fin s)) (hd : Disjoint B T)
    (hc : B.card = T.card) (ρ : ℕ → ℕ) (y g : ℕ) (h : LL b B T ρ (y+1) g)
    (hn : ¬ ∃ j, UT B T j ∧ g + 1 = j*(b+2)+b+1 ∧ y = ρ j*(b+2)+b+1) :
    LL b B T ρ y g ∨ LL b B T ρ y (g+1) := by
  rcases h with h | ⟨j, h1, h2, h3⟩ | ⟨j, h1, h2, h3⟩
  · rcases Lm_V3 b hb B T hd hc g y h with h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inr (Or.inl h)
  · exact Or.inl (Or.inr (Or.inl ⟨j, h1, h2, by omega⟩))
  · by_cases h4 : ρ j*(b+2)+b+1 < y
    · exact Or.inl (Or.inr (Or.inr ⟨j, h1, h2, h4⟩))
    · exact absurd ⟨j, h1, h2, by omega⟩ hn

noncomputable def GG (L : ℕ → ℕ → Prop) (x y : ℕ) : ℕ :=
  @ite ℕ (L y x) (Classical.propDecidable _) 1
    (@ite ℕ (∃ g, g + 1 = x ∧ L y g) (Classical.propDecidable _) 2 0)

noncomputable def FF (L : ℕ → ℕ → Prop) (x y : ℕ) : Fin 3 := ink (x + y + GG L x y)

theorem GG_one {L : ℕ → ℕ → Prop} {x y : ℕ} (h : L y x) : GG L x y = 1 := by
  unfold GG; rw [if_pos h]

theorem GG_two {L : ℕ → ℕ → Prop} {x y : ℕ} (h1 : ¬ L y x) (g : ℕ) (hg : g + 1 = x)
    (h2 : L y g) : GG L x y = 2 := by
  unfold GG; rw [if_neg h1, if_pos ⟨g, hg, h2⟩]

theorem GG_zero {L : ℕ → ℕ → Prop} {x y : ℕ} (h1 : ¬ L y x) (h2 : ∀ g, g + 1 = x → ¬ L y g) :
    GG L x y = 0 := by
  unfold GG; rw [if_neg h1, if_neg (fun ⟨g, hg, hl⟩ => h2 g hg hl)]

theorem GG_cases (L : ℕ → ℕ → Prop) (x y : ℕ) :
    (L y x ∧ GG L x y = 1) ∨ (¬L y x ∧ (∃ g, g+1 = x ∧ L y g) ∧ GG L x y = 2) ∨
    (¬L y x ∧ (∀ g, g + 1 = x → ¬L y g) ∧ GG L x y = 0) := by
  by_cases h1 : L y x
  · exact Or.inl ⟨h1, GG_one h1⟩
  · by_cases h2 : ∃ g, g + 1 = x ∧ L y g
    · obtain ⟨g, hg, hl⟩ := h2
      exact Or.inr (Or.inl ⟨h1, ⟨g, hg, hl⟩, GG_two h1 g hg hl⟩)
    · exact Or.inr (Or.inr ⟨h1, fun g hg hl => h2 ⟨g, hg, hl⟩,
        GG_zero h1 (fun g hg hl => h2 ⟨g, hg, hl⟩)⟩)

theorem FF_h (L : ℕ → ℕ → Prop) (x y : ℕ) (hsep : ∀ g, L y g → ¬L y (g+1) ∧ ¬L y (g+2)) :
    FF L x y ≠ FF L (x+1) y := by
  unfold FF
  apply ink_ne
  rcases GG_cases L x y with ⟨a1, e1⟩ | ⟨a1, ⟨g, hg, a2⟩, e1⟩ | ⟨a1, a2, e1⟩ <;>
    rcases GG_cases L (x+1) y with ⟨c1, e2⟩ | ⟨c1, ⟨g', hg', c2⟩, e2⟩ | ⟨c1, c2, e2⟩ <;>
    rw [e1, e2]
  · omega
  · omega
  · exact absurd a1 (c2 x rfl)
  · subst hg; exact absurd c1 (hsep g a2).2
  · omega
  · omega
  · omega
  · have : g' = x := by omega
    subst this; exact absurd c2 a1
  · omega

theorem FF_v (L : ℕ → ℕ → Prop) (x y : ℕ)
    (V1 : L y x → L (y+1) x ∨ ∃ g, g+1 = x ∧ L (y+1) g)
    (V2 : ∀ g, g + 1 = x → L y g → ¬L (y+1) x)
    (V3 : ∀ g, g + 1 = x → L (y+1) g → L y g ∨ L y x) :
    FF L x y ≠ FF L x (y+1) := by
  unfold FF
  apply ink_ne
  rcases GG_cases L x y with ⟨a1, e1⟩ | ⟨a1, ⟨g, hg, a2⟩, e1⟩ | ⟨a1, a2, e1⟩ <;>
    rcases GG_cases L x (y+1) with ⟨c1, e2⟩ | ⟨c1, ⟨g', hg', c2⟩, e2⟩ | ⟨c1, c2, e2⟩ <;>
    rw [e1, e2]
  · omega
  · omega
  · rcases V1 a1 with h | ⟨g, hg, h⟩
    · exact absurd h c1
    · exact absurd h (c2 g hg)
  · exact absurd c1 (V2 g hg a2)
  · omega
  · omega
  · omega
  · rcases V3 g' hg' c2 with h | h
    · exact absurd h (a2 g' hg')
    · exact absurd h a1
  · omega

theorem F_h {s : ℕ} (b : ℕ) (hb : 2 ≤ b) (B T : Finset (Fin s)) (hd : Disjoint B T)
    (hc : B.card = T.card) (ρ : ℕ → ℕ) (x y : ℕ) :
    FF (LL b B T ρ) x y ≠ FF (LL b B T ρ) (x+1) y :=
  FF_h _ x y (fun g h => LL_sep b hb B T hd hc ρ y g h)

theorem F_v {s : ℕ} (b : ℕ) (hb : 2 ≤ b) (B T : Finset (Fin s)) (hd : Disjoint B T)
    (hc : B.card = T.card) (ρ : ℕ → ℕ) (x y : ℕ)
    (h1 : ¬ ∃ j, UB B T j ∧ x = j*(b+2)+b+1 ∧ y + 1 = ρ j*(b+2)+b+1)
    (h2 : ¬ ∃ j, UT B T j ∧ x = j*(b+2)+b+1 ∧ y = ρ j*(b+2)+b+1) :
    FF (LL b B T ρ) x y ≠ FF (LL b B T ρ) x (y+1) := by
  apply FF_v
  · exact fun h => LL_V1 b hb B T hd hc ρ y x h h1
  · intro g hg h
    subst hg
    exact LL_V2 b hb B T hd hc ρ y g h
  · intro g hg h
    subst hg
    exact LL_V3 b hb B T hd hc ρ y g h h2

theorem F_good {s : ℕ} (b : ℕ) (hb : 2 ≤ b) (B T : Finset (Fin s)) (hd : Disjoint B T)
    (hc : B.card = T.card) (ρ : ℕ → ℕ) (hρ : ∀ j, ρ j < s) : Good s b (FF (LL b B T ρ)) := by
  constructor
  · intro x y _ _ _ _
    exact F_h b hb B T hd hc ρ x y
  · intro x y _ _ k1 k2
    apply F_v b hb B T hd hc ρ x y
    · rintro ⟨j, u, e1, e2⟩
      exact k2 ⟨⟨j, bN_lt u.1⟩, ⟨ρ j, hρ j⟩, e1.symm, e2.symm⟩
    · rintro ⟨j, u, e1, e2⟩
      exact k1 ⟨⟨j, bN_lt u.1⟩, ⟨ρ j, hρ j⟩, e1.symm, e2.symm⟩

theorem G_match {s : ℕ} (b : ℕ) (A : Finset (Fin s)) (off : ℕ) (hoff : off ≤ 1) (v : ℕ → ℕ)
    (hD : Def s b A off v) (L : ℕ → ℕ → Prop) (y : ℕ)
    (hL : ∀ g, L y g ↔ ∃ j ∈ A, g + off = j.val*(b+2)+b+1) (x : ℕ) : GG L x y = v x := by
  by_cases h1 : ∃ j ∈ A, x + off = j.val*(b+2)+b+1
  · rw [hD.1 x h1]; exact GG_one ((hL x).2 h1)
  · by_cases h2 : ∃ j ∈ A, x + off = j.val*(b+2)+b+1+1
    · rw [hD.2.1 x h1 h2]
      obtain ⟨j, hj, e⟩ := h2
      obtain ⟨g, hg⟩ : ∃ g, g + 1 = x := ⟨x - 1, by omega⟩
      exact GG_two (mt (hL x).1 h1) g hg ((hL g).2 ⟨j, hj, by omega⟩)
    · rw [hD.2.2 x h1 h2]
      apply GG_zero (mt (hL x).1 h1)
      intro g hg hl
      obtain ⟨j, hj, e⟩ := (hL g).1 hl
      exact h2 ⟨j, hj, by omega⟩

section bdry
variable {s : ℕ} (b : ℕ) (hb : 2 ≤ b) (B T : Finset (Fin s)) (hd : Disjoint B T)
  (hc : B.card = T.card) (ρ : ℕ → ℕ) (hρ : ∀ j, ρ j < s)
include hb hd hc hρ

theorem LL_row0 (g : ℕ) : LL b B T ρ 0 g ↔ ∃ j ∈ B, g + 0 = j.val*(b+2)+b+1 := by
  rw [← bN_iff B (fun j => g + 0 = j*(b+2)+b+1)]
  constructor
  · rintro (h | ⟨j, u, e, _⟩ | ⟨j, u, e, h⟩)
    · obtain ⟨j, ⟨hj, _⟩, e⟩ := (Lm_row0 b hb B T hd hc g).1 h
      exact ⟨j, hj, e⟩
    · exact ⟨j, u.1, e⟩
    · omega
  · rintro ⟨j, hj, e⟩
    by_cases u : UB B T j
    · exact Or.inr (Or.inl ⟨j, u, e, by omega⟩)
    · exact Or.inl ((Lm_row0 b hb B T hd hc g).2 ⟨j, ⟨hj, u⟩, e⟩)

theorem LL_rowD (g : ℕ) :
    LL b B T ρ (s*(b+2)+b) g ↔ ∃ j ∈ T, g + 1 = j.val*(b+2)+b+1 := by
  rw [← bN_iff T (fun j => g + 1 = j*(b+2)+b+1)]
  constructor
  · rintro (h | ⟨j, u, e, h⟩ | ⟨j, u, e, h⟩)
    · obtain ⟨j, ⟨hj, _⟩, e⟩ := (Lm_rowD b hb B T hd hc g _ (by omega)).1 h
      exact ⟨j, hj, e⟩
    · have := col_gap b (ρ j) s (hρ j); omega
    · exact ⟨j, u.1, e⟩
  · rintro ⟨j, hj, e⟩
    by_cases u : UT B T j
    · have := col_gap b (ρ j) s (hρ j)
      exact Or.inr (Or.inr ⟨j, u, e, by omega⟩)
    · exact Or.inl ((Lm_rowD b hb B T hd hc g _ (by omega)).2 ⟨j, ⟨hj, u⟩, e⟩)

theorem F_bot (bv : ℕ → ℕ) (hB : Def s b B 0 bv) (x : ℕ) :
    FF (LL b B T ρ) x 0 = ink (x + bv x) := by
  unfold FF
  rw [G_match b B 0 (by omega) bv hB _ 0 (fun g => LL_row0 b hb B T hd hc ρ hρ g) x]
  rfl

theorem F_top (tv : ℕ → ℕ) (hT : Def s b T 1 tv) (x : ℕ) :
    FF (LL b B T ρ) x (s*(b+2)+b) = ink (x + (s*(b+2)+b) + tv x) := by
  unfold FF
  rw [G_match b T 1 (by omega) tv hT _ _ (fun g => LL_rowD b hb B T hd hc ρ hρ g) x]

theorem F_left (y : ℕ) : FF (LL b B T ρ) 0 y = ink y := by
  have e : GG (LL b B T ρ) 0 y = 0 := by
    apply GG_zero
    · rintro (h | ⟨j, u, e, _⟩ | ⟨j, u, e, h⟩)
      · have z1 := nn_zero b hb B T hd hc y
        have z2 := nn_one_le b hb B T hd hc y
        unfold Lm at h
        have h' : nn b B T 0 y < nn b B T 1 y := h
        omega
      · omega
      · omega
    · intro g hg; omega
  unfold FF
  rw [e, Nat.zero_add, Nat.add_zero]

theorem LL_right (y g : ℕ) (hg : s*(b+2)+b ≤ g + 1) : ¬ LL b B T ρ y g := by
  rintro (h | ⟨j, u, e, _⟩ | ⟨j, u, e, h⟩)
  · unfold Lm at h
    have e1 : s ≤ (g+1)/(b+2) := (Nat.le_div_iff_mul_le (by omega)).2 (by omega)
    have e2 : s ≤ (g+1+1)/(b+2) := (Nat.le_div_iff_mul_le (by omega)).2 (by omega)
    rw [nn_rowD b hb B T hd hc g y (by omega), nn_rowD b hb B T hd hc (g+1) y (by omega),
      PT_big B T hd hc _ e1, PT_big B T hd hc _ e2] at h
    exact lt_irrefl _ h
  · have := col_gap b j s (bN_lt u.1); omega
  · have := col_gap b j s (bN_lt u.1); omega

theorem F_right (y : ℕ) : FF (LL b B T ρ) (s*(b+2)+b) y = ink (s*(b+2)+b + y) := by
  have e : GG (LL b B T ρ) (s*(b+2)+b) y = 0 := by
    apply GG_zero
    · exact LL_right b hb B T hd hc ρ hρ y _ (by omega)
    · intro g hg; exact LL_right b hb B T hd hc ρ hρ y _ (by omega)
  unfold FF
  rw [e, Nat.add_zero]

theorem col_eq (j j' i' : ℕ) (h : j*(b+2)+b+i' = j'*(b+2)+b+1) (hi : i' ≤ 2) :
    j = j' ∧ i' = 1 := by
  rcases Nat.lt_trichotomy j j' with hj | hj | hj
  · have := col_gap b j j' hj; omega
  · subst hj; exact ⟨rfl, by omega⟩
  · have := col_gap b j' j hj; omega

theorem W0 (j i : ℕ) (hn : ¬ ((UB B T j ∨ UT B T j) ∧ ρ j = i)) :
    wN b (FF (LL b B T ρ)) j i = 0 := by
  unfold wN
  apply rect0
  constructor
  · intro i' _ k _
    exact F_h b hb B T hd hc ρ _ _
  · intro i' hi k hk
    apply F_v b hb B T hd hc ρ
    · rintro ⟨j', u, e1, e2⟩
      obtain ⟨rfl, rfl⟩ := col_eq b hb B T hd hc ρ hρ j j' i' e1 hi
      have := col_eq b hb B T hd hc ρ hρ i (ρ j) (k+1) (by omega) (by omega)
      exact hn ⟨Or.inl u, this.1.symm⟩
    · rintro ⟨j', u, e1, e2⟩
      obtain ⟨rfl, rfl⟩ := col_eq b hb B T hd hc ρ hρ j j' i' e1 hi
      have := col_eq b hb B T hd hc ρ hρ i (ρ j) k (by omega) (by omega)
      exact hn ⟨Or.inr u, this.1.symm⟩

theorem LL_winB (j : ℕ) (hU : UB B T j) (y g : ℕ) (h1 : j*(b+2)+b+1 ≤ g + 2)
    (h2 : g ≤ j*(b+2)+b+2) :
    LL b B T ρ y g ↔ (g = j*(b+2)+b+1 ∧ y < ρ j*(b+2)+b+1) := by
  constructor
  · rintro (h | ⟨j', u, e, h⟩ | ⟨j', u, e, h⟩)
    · exact absurd h (Lm_win b hb B T hd hc j (Or.inl hU) g y (by omega) (by omega))
    · rcases Nat.lt_trichotomy j j' with hj | hj | hj
      · have := col_gap b j j' hj; omega
      · subst hj; exact ⟨e, h⟩
      · have := col_gap b j' j hj; omega
    · rcases Nat.lt_trichotomy j j' with hj | hj | hj
      · have := col_gap b j j' hj; omega
      · subst hj; exact absurd u.1 (fun h => bN_disj B T hd j hU.1 h)
      · have := col_gap b j' j hj; omega
  · rintro ⟨e, h⟩
    exact Or.inr (Or.inl ⟨j, hU, e, h⟩)

theorem LL_winT (j : ℕ) (hU : UT B T j) (y g : ℕ) (h1 : j*(b+2)+b+1 ≤ g + 2)
    (h2 : g ≤ j*(b+2)+b+2) :
    LL b B T ρ y g ↔ (g + 1 = j*(b+2)+b+1 ∧ ρ j*(b+2)+b+1 < y) := by
  constructor
  · rintro (h | ⟨j', u, e, h⟩ | ⟨j', u, e, h⟩)
    · exact absurd h (Lm_win b hb B T hd hc j (Or.inr hU) g y (by omega) (by omega))
    · rcases Nat.lt_trichotomy j j' with hj | hj | hj
      · have := col_gap b j j' hj; omega
      · subst hj; exact absurd hU.1 (fun h => bN_disj B T hd j u.1 h)
      · have := col_gap b j' j hj; omega
    · rcases Nat.lt_trichotomy j j' with hj | hj | hj
      · have := col_gap b j j' hj; omega
      · subst hj; exact ⟨e, h⟩
      · have := col_gap b j' j hj; omega
  · rintro ⟨e, h⟩
    exact Or.inr (Or.inr ⟨j, hU, e, h⟩)

theorem GB (j : ℕ) (hU : UB B T j) (y : ℕ) :
    (y < ρ j*(b+2)+b+1 → GG (LL b B T ρ) (j*(b+2)+b) y = 0 ∧
      GG (LL b B T ρ) (j*(b+2)+b+1) y = 1 ∧ GG (LL b B T ρ) (j*(b+2)+b+2) y = 2) ∧
    (ρ j*(b+2)+b+1 ≤ y → GG (LL b B T ρ) (j*(b+2)+b) y = 0 ∧
      GG (LL b B T ρ) (j*(b+2)+b+1) y = 0 ∧ GG (LL b B T ρ) (j*(b+2)+b+2) y = 0) := by
  have w := fun g h1 h2 => LL_winB b hb B T hd hc ρ hρ j hU y g h1 h2
  constructor
  · intro hy
    refine ⟨GG_zero ?_ ?_, GG_one ?_, GG_two ?_ (j*(b+2)+b+1) rfl ?_⟩
    · rw [w _ (by omega) (by omega)]; omega
    · intro g hg; rw [w _ (by omega) (by omega)]; omega
    · rw [w _ (by omega) (by omega)]; exact ⟨rfl, hy⟩
    · rw [w _ (by omega) (by omega)]; omega
    · rw [w _ (by omega) (by omega)]; exact ⟨rfl, hy⟩
  · intro hy
    refine ⟨GG_zero ?_ ?_, GG_zero ?_ ?_, GG_zero ?_ ?_⟩
    · rw [w _ (by omega) (by omega)]; omega
    · intro g hg; rw [w _ (by omega) (by omega)]; omega
    · rw [w _ (by omega) (by omega)]; omega
    · intro g hg; rw [w _ (by omega) (by omega)]; omega
    · rw [w _ (by omega) (by omega)]; omega
    · intro g hg; rw [w _ (by omega) (by omega)]; omega

theorem GT (j : ℕ) (hU : UT B T j) (y : ℕ) :
    (ρ j*(b+2)+b+1 < y → GG (LL b B T ρ) (j*(b+2)+b) y = 1 ∧
      GG (LL b B T ρ) (j*(b+2)+b+1) y = 2 ∧ GG (LL b B T ρ) (j*(b+2)+b+2) y = 0) ∧
    (y ≤ ρ j*(b+2)+b+1 → GG (LL b B T ρ) (j*(b+2)+b) y = 0 ∧
      GG (LL b B T ρ) (j*(b+2)+b+1) y = 0 ∧ GG (LL b B T ρ) (j*(b+2)+b+2) y = 0) := by
  have w := fun g h1 h2 => LL_winT b hb B T hd hc ρ hρ j hU y g h1 h2
  constructor
  · intro hy
    refine ⟨GG_one ?_, GG_two ?_ (j*(b+2)+b) rfl ?_, GG_zero ?_ ?_⟩
    · rw [w _ (by omega) (by omega)]; exact ⟨rfl, hy⟩
    · rw [w _ (by omega) (by omega)]; omega
    · rw [w _ (by omega) (by omega)]; exact ⟨rfl, hy⟩
    · rw [w _ (by omega) (by omega)]; omega
    · intro g hg; rw [w _ (by omega) (by omega)]; omega
  · intro hy
    refine ⟨GG_zero ?_ ?_, GG_zero ?_ ?_, GG_zero ?_ ?_⟩
    · rw [w _ (by omega) (by omega)]; omega
    · intro g hg; rw [w _ (by omega) (by omega)]; omega
    · rw [w _ (by omega) (by omega)]; omega
    · intro g hg; rw [w _ (by omega) (by omega)]; omega
    · rw [w _ (by omega) (by omega)]; omega
    · intro g hg; rw [w _ (by omega) (by omega)]; omega

end bdry

theorem st_k (n k1 k2 : ℕ) :
    st (ink (n+k1)) (ink (n+k2)) = if (k1 + 1) % 3 = k2 % 3 then 1 else -1 := by
  unfold st
  simp only [ink_val]
  split_ifs <;> omega

theorem R22 (f : ℕ → ℕ → Fin 3) (X Y : ℕ) :
    R f X Y 2 2 = st (f X Y) (f (X+1) Y) + st (f (X+1) Y) (f (X+2) Y)
      + (st (f (X+2) Y) (f (X+2) (Y+1)) + st (f (X+2) (Y+1)) (f (X+2) (Y+2)))
      - (st (f X (Y+2)) (f (X+1) (Y+2)) + st (f (X+1) (Y+2)) (f (X+2) (Y+2)))
      - (st (f X Y) (f X (Y+1)) + st (f X (Y+1)) (f X (Y+2))) := by
  simp only [R, HX2, VY2]

theorem W1 {s : ℕ} (b : ℕ) (hb : 2 ≤ b) (B T : Finset (Fin s)) (hd : Disjoint B T)
    (hc : B.card = T.card) (ρ : ℕ → ℕ) (hρ : ∀ j, ρ j < s) (j : ℕ) (hU : UB B T j) :
    wN b (FF (LL b B T ρ)) j (ρ j) = -6 := by
  have g0 := (GB b hb B T hd hc ρ hρ j hU (ρ j*(b+2)+b)).1 (by omega)
  have g1 := (GB b hb B T hd hc ρ hρ j hU (ρ j*(b+2)+b+1)).2 (by omega)
  have g2 := (GB b hb B T hd hc ρ hρ j hU (ρ j*(b+2)+b+2)).2 (by omega)
  generalize hX : j*(b+2)+b = X at *
  generalize hY : ρ j*(b+2)+b = Y at *
  have f1 : FF (LL b B T ρ) X Y = ink (X+Y+0) := by unfold FF; rw [g0.1]
  have f2 : FF (LL b B T ρ) (X+1) Y = ink (X+Y+2) := by
    unfold FF; rw [g0.2.1]; exact congrArg ink (by omega)
  have f3 : FF (LL b B T ρ) (X+2) Y = ink (X+Y+4) := by
    unfold FF; rw [g0.2.2]; exact congrArg ink (by omega)
  have f4 : FF (LL b B T ρ) (X+2) (Y+1) = ink (X+Y+3) := by
    unfold FF; rw [g1.2.2]; exact congrArg ink (by omega)
  have f5 : FF (LL b B T ρ) (X+2) (Y+2) = ink (X+Y+4) := by
    unfold FF; rw [g2.2.2]; exact congrArg ink (by omega)
  have f6 : FF (LL b B T ρ) (X+1) (Y+2) = ink (X+Y+3) := by
    unfold FF; rw [g2.2.1]; exact congrArg ink (by omega)
  have f7 : FF (LL b B T ρ) X (Y+2) = ink (X+Y+2) := by
    unfold FF; rw [g2.1]; exact congrArg ink (by omega)
  have f8 : FF (LL b B T ρ) X (Y+1) = ink (X+Y+1) := by
    unfold FF; rw [g1.1]; exact congrArg ink (by omega)
  unfold wN
  rw [hX, hY, R22, f1, f2, f3, f4, f5, f6, f7, f8]
  simp only [st_k]
  norm_num

theorem W2 {s : ℕ} (b : ℕ) (hb : 2 ≤ b) (B T : Finset (Fin s)) (hd : Disjoint B T)
    (hc : B.card = T.card) (ρ : ℕ → ℕ) (hρ : ∀ j, ρ j < s) (j : ℕ) (hU : UT B T j) :
    wN b (FF (LL b B T ρ)) j (ρ j) = 6 := by
  have g0 := (GT b hb B T hd hc ρ hρ j hU (ρ j*(b+2)+b)).2 (by omega)
  have g1 := (GT b hb B T hd hc ρ hρ j hU (ρ j*(b+2)+b+1)).2 (by omega)
  have g2 := (GT b hb B T hd hc ρ hρ j hU (ρ j*(b+2)+b+2)).1 (by omega)
  generalize hX : j*(b+2)+b = X at *
  generalize hY : ρ j*(b+2)+b = Y at *
  have f1 : FF (LL b B T ρ) X Y = ink (X+Y+0) := by unfold FF; rw [g0.1]
  have f2 : FF (LL b B T ρ) (X+1) Y = ink (X+Y+1) := by
    unfold FF; rw [g0.2.1]; exact congrArg ink (by omega)
  have f3 : FF (LL b B T ρ) (X+2) Y = ink (X+Y+2) := by
    unfold FF; rw [g0.2.2]; exact congrArg ink (by omega)
  have f4 : FF (LL b B T ρ) (X+2) (Y+1) = ink (X+Y+3) := by
    unfold FF; rw [g1.2.2]; exact congrArg ink (by omega)
  have f5 : FF (LL b B T ρ) (X+2) (Y+2) = ink (X+Y+4) := by
    unfold FF; rw [g2.2.2]; exact congrArg ink (by omega)
  have f6 : FF (LL b B T ρ) (X+1) (Y+2) = ink (X+Y+5) := by
    unfold FF; rw [g2.2.1]; exact congrArg ink (by omega)
  have f7 : FF (LL b B T ρ) X (Y+2) = ink (X+Y+3) := by
    unfold FF; rw [g2.1]; exact congrArg ink (by omega)
  have f8 : FF (LL b B T ρ) X (Y+1) = ink (X+Y+1) := by
    unfold FF; rw [g1.1]; exact congrArg ink (by omega)
  unfold wN
  rw [hX, hY, R22, f1, f2, f3, f4, f5, f6, f7, f8]
  simp only [st_k]
  norm_num

noncomputable def rho {s : ℕ} (B T : Finset (Fin s)) (N : ℕ) (hN : (Uset B T).card = N)
    (z : Fin N → Fin s) (q : ℕ) : ℕ :=
  if h : q ∈ Uset B T then (z (Finset.equivFinOfCardEq hN ⟨q, h⟩)).val else 0

theorem rho_lt {s : ℕ} (hs : 1 ≤ s) (B T : Finset (Fin s)) (N : ℕ) (hN : (Uset B T).card = N)
    (z : Fin N → Fin s) (q : ℕ) : rho B T N hN z q < s := by
  unfold rho
  split_ifs
  · exact Fin.isLt _
  · omega

theorem rho_eq {s : ℕ} (B T : Finset (Fin s)) (N : ℕ) (hN : (Uset B T).card = N)
    (z : Fin N → Fin s) (q : ℕ) (h : q ∈ Uset B T) :
    rho B T N hN z q = (z (Finset.equivFinOfCardEq hN ⟨q, h⟩)).val := dif_pos h

theorem upper {s : ℕ} (hs : 1 ≤ s) (b : ℕ) (hb : 2 ≤ b) (B T : Finset (Fin s))
    (hd : Disjoint B T) (hc : B.card = T.card) (N : ℕ) (hN : (Uset B T).card = N) :
    ∃ F : (Fin N → Fin s) → ℕ → ℕ → Fin 3,
      (∀ z, Good s b (F z) ∧
        (∀ bv, Def s b B 0 bv → ∀ x, F z x 0 = ink (x + bv x)) ∧
        (∀ tv, Def s b T 1 tv → ∀ x, F z x (s*(b+2)+b) = ink (x + (s*(b+2)+b) + tv x)) ∧
        (∀ y, F z 0 y = ink y) ∧ (∀ y, F z (s*(b+2)+b) y = ink (s*(b+2)+b + y)) ∧
        (∀ (dp : DecidablePred fun a : Fin s × Fin s => wN b (F z) a.1.val a.2.val ≠ 0),
          (@Finset.filter _ _ dp Finset.univ).card = N)) ∧
      (∀ z z', z ≠ z' →
        ∃ a : Fin s × Fin s, wN b (F z) a.1.val a.2.val ≠ wN b (F z') a.1.val a.2.val) := by
  refine ⟨fun z => FF (LL b B T (rho B T N hN z)), fun z => ?_, ?_⟩
  · have hρ := fun j => rho_lt hs B T N hN z j
    refine ⟨F_good b hb B T hd hc _ hρ, fun bv h x => F_bot b hb B T hd hc _ hρ bv h x,
      fun tv h x => F_top b hb B T hd hc _ hρ tv h x, fun y => F_left b hb B T hd hc _ hρ y,
      fun y => F_right b hb B T hd hc _ hρ y, ?_⟩
    intro dp
    have hiff : ∀ a : Fin s × Fin s,
        wN b (FF (LL b B T (rho B T N hN z))) a.1.val a.2.val ≠ 0 ↔
          (a.1.val ∈ Uset B T ∧ rho B T N hN z a.1.val = a.2.val) := by
      intro a
      constructor
      · intro h
        by_contra hn
        apply h
        apply W0 b hb B T hd hc _ hρ
        rintro ⟨hu, e⟩
        exact hn ⟨(mem_U B T _).2 hu, e⟩
      · rintro ⟨hu, e⟩
        rw [← e]
        rcases (mem_U B T _).1 hu with u | u
        · rw [W1 b hb B T hd hc _ hρ _ u]; norm_num
        · rw [W2 b hb B T hd hc _ hρ _ u]; norm_num
    have e : @Finset.filter _ _ dp Finset.univ = Finset.univ.filter (fun a : Fin s × Fin s =>
        a.1.val ∈ Uset B T ∧ rho B T N hN z a.1.val = a.2.val) := by
      ext a
      rw [mem_filter_g, mem_filter_g]
      exact and_congr_right (fun _ => hiff a)
    rw [e]
    refine Eq.trans ?_ hN
    apply Finset.card_bij (fun a _ => a.1.val)
    · intro a ha; exact (mem_filter_g.1 ha).2.1
    · intro a1 h1 a2 h2 e
      have e1 := (mem_filter_g.1 h1).2.2
      have e2 := (mem_filter_g.1 h2).2.2
      have e' : a1.1.val = a2.1.val := e
      apply Prod.ext
      · exact Fin.ext e'
      · apply Fin.ext; rw [← e1, ← e2, e']
    · intro q hq
      have hqs : q < s := by
        rcases (mem_U B T q).1 hq with u | u <;> exact bN_lt u.1
      exact ⟨(⟨q, hqs⟩, ⟨rho B T N hN z q, hρ q⟩),
        mem_filter_g.2 ⟨Finset.mem_univ _, hq, rfl⟩, rfl⟩
  · intro z z' hne
    obtain ⟨k, hk⟩ := Function.ne_iff.1 hne
    have hρ := fun j => rho_lt hs B T N hN z j
    have hρ' := fun j => rho_lt hs B T N hN z' j
    have hq : ((Finset.equivFinOfCardEq hN).symm k).val ∈ Uset B T :=
      ((Finset.equivFinOfCardEq hN).symm k).2
    have r1 : rho B T N hN z ((Finset.equivFinOfCardEq hN).symm k).val = (z k).val := by
      rw [rho_eq B T N hN z _ hq]
      show (z ((Finset.equivFinOfCardEq hN) ((Finset.equivFinOfCardEq hN).symm k))).val = _
      rw [Equiv.apply_symm_apply]
    have r2 : rho B T N hN z' ((Finset.equivFinOfCardEq hN).symm k).val = (z' k).val := by
      rw [rho_eq B T N hN z' _ hq]
      show (z' ((Finset.equivFinOfCardEq hN) ((Finset.equivFinOfCardEq hN).symm k))).val = _
      rw [Equiv.apply_symm_apply]
    have hqs : ((Finset.equivFinOfCardEq hN).symm k).val < s := by
      rcases (mem_U B T _).1 hq with u | u <;> exact bN_lt u.1
    refine ⟨(⟨_, hqs⟩, z k), ?_⟩
    show wN b (FF (LL b B T (rho B T N hN z))) ((Finset.equivFinOfCardEq hN).symm k).val (z k).val
      ≠ wN b (FF (LL b B T (rho B T N hN z'))) ((Finset.equivFinOfCardEq hN).symm k).val (z k).val
    rw [W0 b hb B T hd hc _ hρ' _ _ (by
      rintro ⟨_, e'⟩
      rw [r2] at e'
      exact hk (Fin.ext e'.symm))]
    rw [← r1]
    rcases (mem_U B T _).1 hq with u | u
    · rw [W1 b hb B T hd hc _ hρ _ u]; norm_num
    · rw [W2 b hb B T hd hc _ hρ _ u]; norm_num

theorem final : (letI : ∀ R : Prop, Decidable R := Classical.propDecidable
∀ (s b : Nat), 1 ≤ s → 2 ≤ b →
  let c := fun (j : Fin s) => j.val*(b+2)+b+1
  let D := s*(b+2)+b
  let C := Nat → Nat → Fin 3
  let keep := fun (x y : Nat) => ¬ ∃ j i : Fin s, c j = x ∧ c i = y
  let ink := fun n : Nat => Fin.ofNat 3 n
  let step := fun (u v : Fin 3) => if (u.val+1)%3=v.val then (1:Int) else -1
  let wind := fun (f : C) (a : Fin s × Fin s) =>
    let x := c a.1 - 1
    let y := c a.2 - 1
    ∑ t ∈ Finset.range 2,
      (step (f (x+t) y) (f (x+t+1) y) +
       step (f (x+2) (y+t)) (f (x+2) (y+t+1)) -
       step (f (x+t) (y+2)) (f (x+t+1) (y+2)) -
       step (f x (y+t)) (f x (y+t+1)))
  let pre := fun (A : Finset (Fin s)) (q : Nat) => (A.filter (fun j => j.val < q)).card
  ∀ B T : Finset (Fin s), Disjoint B T → B.card = T.card →
    let bot := fun (x : Nat) =>
      if ∃ j ∈ B, x = c j then 1 else if ∃ j ∈ B, x = c j+1 then 2 else 0
    let top := fun (x : Nat) =>
      if ∃ j ∈ T, x+1 = c j then 1 else if ∃ j ∈ T, x = c j then 2 else 0
    let good := fun (f : C) =>
      (∀ x, x ≤ D → f x 0 = ink (x+bot x) ∧ f x D = ink (x+D+top x)) ∧
      (∀ y, y ≤ D → f 0 y = ink y ∧ f D y = ink (D+y)) ∧
      (∀ x y, x < D → y ≤ D → keep x y → keep (x+1) y → f x y ≠ f (x+1) y) ∧
      (∀ x y, x ≤ D → y < D → keep x y → keep x (y+1) → f x y ≠ f x (y+1))
    let d := (Finset.range (s+1)).sup (fun q => pre B q - pre T q)
    let N := 2*d
    let support := fun (f : C) =>
      (Finset.univ.filter (fun a : Fin s × Fin s => wind f a ≠ 0)).card
    (∀ f : C, good f → N ≤ support f) ∧
      ∃ code : (Fin N → Fin s) → (Fin s × Fin s → Int),
        Function.Injective code ∧ ∀ z, ∃ f : C,
          good f ∧ support f = N ∧ ∀ a, wind f a = 6 * code z a) := by
  intro s b hs hb c D C keep ink' step' wind' pre' B T hBT hcard bot top good d N support
  have hBdef : Def s b B 0 bot :=
    ⟨fun x h => by simp only [bot]; exact if_pos h,
     fun x h1 h2 => by simp only [bot]; exact (if_neg h1).trans (if_pos h2),
     fun x h1 h2 => by simp only [bot]; exact (if_neg h1).trans (if_neg h2)⟩
  have hTdef : Def s b T 1 top :=
    ⟨fun x h => by simp only [top]; exact if_pos h,
     fun x h1 h2 => by
      simp only [top]
      obtain ⟨j, hj, e⟩ := h2
      exact (if_neg h1).trans (if_pos ⟨j, hj, Nat.succ.inj e⟩),
     fun x h1 h2 => by
      simp only [top]
      exact (if_neg h1).trans (if_neg (fun ⟨j, hj, e⟩ => h2 ⟨j, hj, congrArg (· + 1) e⟩))⟩
  have hstep : ∀ u v, step' u v = st u v := by
    intro u v
    by_cases hh : (u.val+1) % 3 = v.val
    · simp only [step', st, hh, ↓reduceIte]
    · simp only [step', st, hh, ↓reduceIte]
  have hw : ∀ (f : ℕ → ℕ → Fin 3) (a : Fin s × Fin s), wind' f a = wN b f a.1.val a.2.val := by
    intro f a
    have ex : c a.1 - 1 = a.1.val*(b+2)+b := by simp only [c]; omega
    have ey : c a.2 - 1 = a.2.val*(b+2)+b := by simp only [c]; omega
    simp only [wind', hstep, ex, ey, wN, R, HX, VY, Finset.sum_range_succ, Finset.sum_range_zero]
    ring
  have hpre : ∀ (A : Finset (Fin s)) (q : ℕ), pre' A q = pre A q := by
    intro A q
    apply congrArg Finset.card
    ext j
    rw [mem_filter_g, mem_filter_g]
  have hsupp : ∀ f : ℕ → ℕ → Fin 3, support f
      = (Finset.univ.filter (fun a : Fin s × Fin s => wN b f a.1.val a.2.val ≠ 0)).card := by
    intro f
    apply congrArg Finset.card
    ext a
    rw [mem_filter_g, mem_filter_g, hw]
  have hdS : (d : ℤ) = Sx B T 0 := by
    rw [← d_eq B T hcard]
    simp only [d, hpre]
  refine ⟨?_, ?_⟩
  · intro f hgood
    obtain ⟨h1, h2, h3, h4⟩ := hgood
    have hg : Good s b f := ⟨h3, h4⟩
    obtain ⟨q, hq, hqe⟩ := Finset.exists_mem_eq_sup (Finset.range (s+1)) ⟨0, by simp⟩
      (fun q => pre' B q - pre' T q)
    have key := lower s b hb B T hcard bot top hBdef hTdef f hg
      (fun x hx => by rw [Nat.zero_add]; exact (h1 x hx).1)
      (fun x hx => by rw [Nat.add_comm (s*(b+2)+b) x]; exact (h1 x hx).2)
      (fun y hy => (h2 y hy).1) (fun y hy => (h2 y hy).2) q
      (by have := Finset.mem_range.1 hq; omega)
    have hdq : d = pre B q - pre T q := by rw [← hpre, ← hpre]; exact hqe
    show 2 * d ≤ support f
    rw [hsupp f, hdq]
    exact key
  · have hN : (Uset B T).card = N := by
      have := card_U B T hBT hcard
      show (Uset B T).card = 2 * d
      omega
    obtain ⟨F, hF, hinj⟩ := upper hs b hb B T hBT hcard N hN
    refine ⟨fun z a => wN b (F z) a.1.val a.2.val / 6, ?_, fun z => ⟨F z, ?_, ?_, ?_⟩⟩
    · intro z z' h
      by_contra hne
      obtain ⟨a, ha⟩ := hinj z z' hne
      apply ha
      have h' : wN b (F z) a.1.val a.2.val / 6 = wN b (F z') a.1.val a.2.val / 6 := congrFun h a
      have r1 := wN_range s b (F z) (hF z).1 a.1.val a.2.val a.1.isLt a.2.isLt
      have r2 := wN_range s b (F z') (hF z').1 a.1.val a.2.val a.1.isLt a.2.isLt
      omega
    · exact ⟨fun x hx => ⟨(hF z).2.1 bot hBdef x, (hF z).2.2.1 top hTdef x⟩,
        fun y hy => ⟨(hF z).2.2.2.1 y, (hF z).2.2.2.2.1 y⟩, (hF z).1.1, (hF z).1.2⟩
    · rw [hsupp]
      exact (hF z).2.2.2.2.2 _
    · intro a
      show wind' (F z) a = 6 * (wN b (F z) a.1.val a.2.val / 6)
      rw [hw]
      have r1 := wN_range s b (F z) (hF z).1 a.1.val a.2.val a.1.isLt a.2.isLt
      omega

end PEqualNP.Outside.L_lib_2265

theorem PEqualNP.Outside.L_lib_2265 : (letI : ∀ R : Prop, Decidable R := Classical.propDecidable
∀ (s b : Nat), 1 ≤ s → 2 ≤ b →
  let c := fun (j : Fin s) => j.val*(b+2)+b+1
  let D := s*(b+2)+b
  let C := Nat → Nat → Fin 3
  let keep := fun (x y : Nat) => ¬ ∃ j i : Fin s, c j = x ∧ c i = y
  let ink := fun n : Nat => Fin.ofNat 3 n
  let step := fun (u v : Fin 3) => if (u.val+1)%3=v.val then (1:Int) else -1
  let wind := fun (f : C) (a : Fin s × Fin s) =>
    let x := c a.1 - 1
    let y := c a.2 - 1
    ∑ t ∈ Finset.range 2,
      (step (f (x+t) y) (f (x+t+1) y) +
       step (f (x+2) (y+t)) (f (x+2) (y+t+1)) -
       step (f (x+t) (y+2)) (f (x+t+1) (y+2)) -
       step (f x (y+t)) (f x (y+t+1)))
  let pre := fun (A : Finset (Fin s)) (q : Nat) => (A.filter (fun j => j.val < q)).card
  ∀ B T : Finset (Fin s), Disjoint B T → B.card = T.card →
    let bot := fun (x : Nat) =>
      if ∃ j ∈ B, x = c j then 1 else if ∃ j ∈ B, x = c j+1 then 2 else 0
    let top := fun (x : Nat) =>
      if ∃ j ∈ T, x+1 = c j then 1 else if ∃ j ∈ T, x = c j then 2 else 0
    let good := fun (f : C) =>
      (∀ x, x ≤ D → f x 0 = ink (x+bot x) ∧ f x D = ink (x+D+top x)) ∧
      (∀ y, y ≤ D → f 0 y = ink y ∧ f D y = ink (D+y)) ∧
      (∀ x y, x < D → y ≤ D → keep x y → keep (x+1) y → f x y ≠ f (x+1) y) ∧
      (∀ x y, x ≤ D → y < D → keep x y → keep x (y+1) → f x y ≠ f x (y+1))
    let d := (Finset.range (s+1)).sup (fun q => pre B q - pre T q)
    let N := 2*d
    let support := fun (f : C) =>
      (Finset.univ.filter (fun a : Fin s × Fin s => wind f a ≠ 0)).card
    (∀ f : C, good f → N ≤ support f) ∧
      ∃ code : (Fin N → Fin s) → (Fin s × Fin s → Int),
        Function.Injective code ∧ ∀ z, ∃ f : C,
          good f ∧ support f = N ∧ ∀ a, wind f a = 6 * code z a) := by
  exact PEqualNP.Outside.L_lib_2265.final
