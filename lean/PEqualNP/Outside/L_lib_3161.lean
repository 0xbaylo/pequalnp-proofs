import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_3161

abbrev Pm := Equiv.Perm (Fin 3)
abbrev Bd := Fin 3 → Fin 3 → Bool

def maskOf (L : List ℕ) : ℕ := L.foldr (fun t acc => acc ||| (1 <<< t)) 0

theorem testBit_maskOf (L : List ℕ) (k : ℕ) : (maskOf L).testBit k = true ↔ k ∈ L := by
  induction L with
  | nil => simp [maskOf]
  | cons t L ih =>
    show (maskOf L ||| (1 <<< t)).testBit k = true ↔ _
    rw [Nat.testBit_lor, Bool.or_eq_true, ih, Nat.one_shiftLeft, Nat.testBit_two_pow, List.mem_cons]
    constructor
    · rintro (h | h)
      · exact Or.inr h
      · exact Or.inl (of_decide_eq_true h).symm
    · rintro (h | h)
      · exact Or.inr (decide_eq_true h.symm)
      · exact Or.inl h

theorem maskOf_lt (w : ℕ) (L : List ℕ) (h : ∀ t ∈ L, t < w) : maskOf L < 2 ^ w := by
  induction L with
  | nil => simp [maskOf]
  | cons t L ih =>
    show maskOf L ||| (1 <<< t) < 2 ^ w
    apply Nat.or_lt_two_pow (ih fun s hs => h s (List.mem_cons_of_mem _ hs))
    rw [Nat.one_shiftLeft]
    exact Nat.pow_lt_pow_right (by norm_num) (h t (by simp))

def tab : Fin 6 → Fin 3 → Fin 3 :=
  ![![0, 1, 2], ![1, 2, 0], ![2, 0, 1], ![1, 0, 2], ![0, 2, 1], ![2, 1, 0]]

def mulF : Fin 6 → Fin 6 → Fin 6 :=
  ![![0, 1, 2, 3, 4, 5], ![1, 2, 0, 5, 3, 4], ![2, 0, 1, 4, 5, 3],
    ![3, 4, 5, 0, 1, 2], ![4, 5, 3, 2, 0, 1], ![5, 3, 4, 1, 2, 0]]

def invF : Fin 6 → Fin 6 := ![0, 2, 1, 3, 4, 5]

def evF : Fin 6 → Bool := ![true, true, true, false, false, false]

theorem tab_li : ∀ (i : Fin 6) (x : Fin 3), tab (invF i) (tab i x) = x := by decide
theorem tab_ri : ∀ (i : Fin 6) (x : Fin 3), tab i (tab (invF i) x) = x := by decide
theorem tab_mul : ∀ (i j : Fin 6) (x : Fin 3), tab (mulF i j) x = tab i (tab j x) := by decide

def pp (i : Fin 6) : Pm := ⟨tab i, tab (invF i), fun x => tab_li i x, fun x => tab_ri i x⟩

theorem pp_inj {i j : Fin 6} (h : pp i = pp j) : i = j := by
  have key : ∀ i j : Fin 6, (∀ x, tab i x = tab j x) → i = j := by decide
  exact key i j fun x => congrArg (fun g : Pm => g x) h

theorem pp_zero : pp 0 = 1 := by
  apply Equiv.ext
  intro x
  rw [Equiv.Perm.one_apply]
  show tab 0 x = x
  revert x
  decide

theorem pp_mul (i j : Fin 6) : pp i * pp j = pp (mulF i j) := by
  apply Equiv.ext
  intro x
  rw [Equiv.Perm.mul_apply]
  exact (tab_mul i j x).symm

theorem pp_surj (g : Pm) : ∃ i, g = pp i := by
  have h3 : ∀ a b c : Fin 3, a ≠ b → a ≠ c → b ≠ c →
      ∃ i : Fin 6, tab i 0 = a ∧ tab i 1 = b ∧ tab i 2 = c := by decide
  have d01 : g 0 ≠ g 1 := fun e => absurd (g.injective e) (by decide)
  have d02 : g 0 ≠ g 2 := fun e => absurd (g.injective e) (by decide)
  have d12 : g 1 ≠ g 2 := fun e => absurd (g.injective e) (by decide)
  obtain ⟨i, h0, h1, h2⟩ := h3 _ _ _ d01 d02 d12
  refine ⟨i, Equiv.ext fun x => ?_⟩
  have hx : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 := by decide
  rcases hx x with rfl | rfl | rfl
  · exact h0.symm
  · exact h1.symm
  · exact h2.symm

theorem pp_symm (i : Fin 6) : (pp i).symm = pp (invF i) := Equiv.ext fun _ => rfl

def Ev (u : Pm) : Prop := u = 1 ∨ ∀ a : Fin 3, u a ≠ a

def Exc (S : Set Pm) : Prop :=
  ∃ u v : Pm, u ≠ v ∧ (Ev u ↔ Ev v) ∧ S = {g | g ≠ u ∧ g ≠ v}

theorem ev_pp (i : Fin 6) : Ev (pp i) ↔ evF i = true := by
  have key : ∀ i : Fin 6, (i = 0 ∨ ∀ a : Fin 3, tab i a ≠ a) ↔ evF i = true := by decide
  rw [← key]
  unfold Ev
  have h1 : pp i = 1 ↔ i = 0 := by
    constructor
    · intro h
      exact pp_inj (h.trans pp_zero.symm)
    · intro h
      subst h
      exact pp_zero
  rw [h1]
  exact Iff.rfl

def Mt (X : Set Pm) (m : ℕ) : Prop := ∀ k : Fin 6, pp k ∈ X ↔ m.testBit k.val = true

theorem match_exists (X : Set Pm) : ∃ m, m < 64 ∧ Mt X m := by
  classical
  refine ⟨maskOf (((List.finRange 6).filter fun k => decide (pp k ∈ X)).map Fin.val),
    maskOf_lt 6 _ ?_, ?_⟩
  · intro t ht
    simp only [List.mem_map] at ht
    obtain ⟨k, -, rfl⟩ := ht
    exact k.isLt
  · intro k
    rw [testBit_maskOf]
    simp only [List.mem_map, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
    constructor
    · intro h
      exact ⟨k, h, rfl⟩
    · rintro ⟨k', h, e⟩
      rwa [← Fin.ext e]

theorem match_unique {X Y : Set Pm} {m : ℕ} (hX : Mt X m) (hY : Mt Y m) : X = Y := by
  ext g
  obtain ⟨i, rfl⟩ := pp_surj g
  rw [hX, hY]

def excList : List ℕ := [15, 23, 39, 57, 58, 60]

theorem exc_to {X : Set Pm} {m : ℕ} (hM : Mt X m) (hm : m < 64) (h : Exc X) : m ∈ excList := by
  have key : ∀ m : Fin 64, ∀ i j : Fin 6, i ≠ j → evF i = evF j →
      (∀ k : Fin 6, m.val.testBit k.val = (decide (k ≠ i) && decide (k ≠ j))) →
        m.val ∈ excList := by
    decide +kernel
  obtain ⟨u, v, huv, hev, hX⟩ := h
  obtain ⟨i, rfl⟩ := pp_surj u
  obtain ⟨j, rfl⟩ := pp_surj v
  refine key ⟨m, hm⟩ i j (fun e => huv (congrArg pp e)) ?_ ?_
  · rw [ev_pp, ev_pp] at hev
    exact Bool.eq_iff_iff.mpr hev
  · intro k
    apply Bool.eq_iff_iff.mpr
    rw [← hM k, hX]
    show (pp k ≠ pp i ∧ pp k ≠ pp j) ↔ _
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨fun h => ⟨fun e => h.1 (congrArg pp e), fun e => h.2 (congrArg pp e)⟩,
      fun h => ⟨fun e => h.1 (pp_inj e), fun e => h.2 (pp_inj e)⟩⟩

theorem exc_of {X : Set Pm} {m : ℕ} (hM : Mt X m) (h : m ∈ excList) : Exc X := by
  have key : ∀ m ∈ excList, ∃ i j : Fin 6, i ≠ j ∧ evF i = evF j ∧
      ∀ k : Fin 6, m.testBit k.val = (decide (k ≠ i) && decide (k ≠ j)) := by
    decide +kernel
  obtain ⟨i, j, hij, he, hk⟩ := key m h
  refine ⟨pp i, pp j, fun e => hij (pp_inj e), by rw [ev_pp, ev_pp, he], ?_⟩
  ext g
  obtain ⟨k, rfl⟩ := pp_surj g
  rw [hM k, hk k]
  show _ ↔ (pp k ≠ pp i ∧ pp k ≠ pp j)
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨fun h => ⟨fun e => h.1 (pp_inj e), fun e => h.2 (pp_inj e)⟩,
    fun h => ⟨fun e => h.1 (congrArg pp e), fun e => h.2 (congrArg pp e)⟩⟩

def Ech (n : ℕ) (B : Fin n → Bd) : Set Pm :=
  {x | ∃ c : Fin (n + 1) → Pm, c 0 = 1 ∧ c (Fin.last n) = x ∧
    ∀ (i : Fin n) (a b : Fin 3), B i a b = true → c i.castSucc a ≠ c i.succ b}

def Aset (D : Bd) : Set Pm := {k | ∀ a b : Fin 3, D a b = true → k b ≠ a}

def PS (A X : Set Pm) : Set Pm := {x | ∃ k ∈ A, ∃ y ∈ X, x = k * y}

theorem ech_zero (B : Fin 0 → Bd) : Ech 0 B = {1} := by
  ext x
  constructor
  · rintro ⟨c, h0, hl, -⟩
    rw [Set.mem_singleton_iff, ← hl]
    exact h0
  · intro hx
    rw [Set.mem_singleton_iff] at hx
    subst hx
    exact ⟨fun _ => 1, rfl, rfl, fun i => i.elim0⟩

theorem ech_succ (n : ℕ) (B : Fin (n + 1) → Bd) :
    Ech (n + 1) B = PS (Aset (B 0)) (Ech n (fun i => B i.succ)) := by
  ext x
  constructor
  · rintro ⟨c, h0, hl, hc⟩
    refine ⟨c 1, ?_, (c 1)⁻¹ * x, ⟨fun i => (c 1)⁻¹ * c i.succ, ?_, ?_, ?_⟩, ?_⟩
    · intro a b hab e
      have h := hc 0 a b hab
      rw [Fin.castSucc_zero, h0, Fin.succ_zero_eq_one, Equiv.Perm.one_apply] at h
      exact h e.symm
    · show (c 1)⁻¹ * c (0 : Fin (n + 1)).succ = 1
      rw [Fin.succ_zero_eq_one, inv_mul_cancel]
    · show (c 1)⁻¹ * c (Fin.last n).succ = (c 1)⁻¹ * x
      rw [Fin.succ_last, hl]
    · intro i a b hab
      have h := hc i.succ a b hab
      rw [← Fin.succ_castSucc] at h
      show ((c 1)⁻¹ * c i.castSucc.succ) a ≠ ((c 1)⁻¹ * c i.succ.succ) b
      rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
      intro e
      exact h ((c 1)⁻¹.injective e)
    · rw [mul_inv_cancel_left]
  · rintro ⟨k, hk, y, ⟨c, h0, hl, hc⟩, rfl⟩
    refine ⟨Fin.cons 1 (fun i => k * c i), rfl, ?_, ?_⟩
    · rw [← Fin.succ_last, Fin.cons_succ, hl]
    · intro i a b
      refine Fin.cases ?_ (fun j => ?_) i
      · intro hab
        rw [Fin.castSucc_zero, Fin.cons_zero, Fin.cons_succ, h0, mul_one, Equiv.Perm.one_apply]
        exact fun e => hk a b hab e.symm
      · intro hab
        rw [← Fin.succ_castSucc, Fin.cons_succ, Fin.cons_succ, Equiv.Perm.mul_apply,
          Equiv.Perm.mul_apply]
        intro e
        exact hc j a b hab (k.injective e)

def prodM (a m : ℕ) : ℕ :=
  maskOf ((((List.finRange 6) ×ˢ (List.finRange 6)).filter fun p =>
    a.testBit p.1.val && m.testBit p.2.val).map fun p => (mulF p.1 p.2).val)

theorem prodM_lt (a m : ℕ) : prodM a m < 64 := by
  apply maskOf_lt 6
  intro t ht
  simp only [List.mem_map] at ht
  obtain ⟨p, -, rfl⟩ := ht
  exact (mulF p.1 p.2).isLt

theorem mt_PS {A X : Set Pm} {a m : ℕ} (hA : Mt A a) (hX : Mt X m) :
    Mt (PS A X) (prodM a m) := by
  intro t
  rw [prodM, testBit_maskOf]
  simp only [List.mem_map, List.mem_filter, List.mem_product, List.mem_finRange, true_and,
    Bool.and_eq_true, Prod.exists]
  constructor
  · rintro ⟨k, hk, y, hy, e⟩
    obtain ⟨i, rfl⟩ := pp_surj k
    obtain ⟨j, rfl⟩ := pp_surj y
    rw [pp_mul] at e
    exact ⟨i, j, ⟨(hA i).1 hk, (hX j).1 hy⟩, by rw [pp_inj e]⟩
  · rintro ⟨i, j, ⟨hi, hj⟩, e⟩
    refine ⟨pp i, (hA i).2 hi, pp j, (hX j).2 hj, ?_⟩
    rw [pp_mul, Fin.ext e]

def invM (m : ℕ) : ℕ :=
  maskOf (((List.finRange 6).filter fun k => m.testBit (invF k).val).map Fin.val)

theorem invM_lt (m : ℕ) : invM m < 64 := by
  apply maskOf_lt 6
  intro t ht
  simp only [List.mem_map] at ht
  obtain ⟨p, -, rfl⟩ := ht
  exact p.isLt

theorem mt_inv {X : Set Pm} {m : ℕ} (hX : Mt X m) : Mt {g | g.symm ∈ X} (invM m) := by
  intro k
  rw [invM, testBit_maskOf]
  simp only [List.mem_map, List.mem_filter, List.mem_finRange, true_and]
  show (pp k).symm ∈ X ↔ _
  rw [pp_symm, hX]
  constructor
  · intro h
    exact ⟨k, h, rfl⟩
  · rintro ⟨k', h, e⟩
    rwa [← Fin.ext e]

def boardOf (n : ℕ) : Bd := fun a b => n.testBit (3 * a.val + b.val)

def Abit (n : ℕ) (k : Fin 6) : Bool :=
  decide (∀ a b : Fin 3, n.testBit (3 * a.val + b.val) = true → tab k b ≠ a)

def aMask (n : ℕ) : ℕ := maskOf (((List.finRange 6).filter fun k => Abit n k).map Fin.val)

theorem mt_A (n : ℕ) : Mt (Aset (boardOf n)) (aMask n) := by
  intro k
  rw [aMask, testBit_maskOf]
  simp only [List.mem_map, List.mem_filter, List.mem_finRange, true_and]
  constructor
  · intro h
    refine ⟨k, ?_, rfl⟩
    simp only [Abit, decide_eq_true_eq]
    exact h
  · rintro ⟨k', h, e⟩
    rw [← Fin.ext e]
    simp only [Abit, decide_eq_true_eq] at h
    exact h

theorem board_code (D : Bd) : ∃ n, n < 512 ∧ boardOf n = D := by
  refine ⟨maskOf ((((List.finRange 3) ×ˢ (List.finRange 3)).filter fun p => D p.1 p.2).map
    fun p => 3 * p.1.val + p.2.val), ?_, ?_⟩
  · apply maskOf_lt 9
    intro t ht
    simp only [List.mem_map] at ht
    obtain ⟨p, -, rfl⟩ := ht
    have h1 := p.1.isLt
    have h2 := p.2.isLt
    omega
  · funext a b
    apply Bool.eq_iff_iff.mpr
    show (maskOf _).testBit _ = true ↔ _
    rw [testBit_maskOf]
    simp only [List.mem_map, List.mem_filter, List.mem_product, List.mem_finRange, true_and,
      Prod.exists]
    constructor
    · rintro ⟨x, y, h, e⟩
      have hx := x.isLt
      have hy := y.isLt
      have ha := a.isLt
      have hb := b.isLt
      have e1 : x = a := Fin.ext (by omega)
      have e2 : y = b := Fin.ext (by omega)
      subst e1
      subst e2
      exact h
    · intro h
      exact ⟨a, b, h, rfl⟩

theorem mt_one : Mt {1} 1 := by
  intro k
  rw [Set.mem_singleton_iff]
  constructor
  · intro h
    rw [pp_inj (h.trans pp_zero.symm)]
    rfl
  · intro h
    have key : ∀ k : Fin 6, Nat.testBit 1 k.val = true → k = 0 := by decide
    rw [key k h, pp_zero]

theorem decK : ∀ a : Fin 64, a.val ∉ excList → ∀ m : Fin 64, m.val ∉ excList →
    prodM a.val m.val ∉ excList := by
  decide +kernel

theorem decG : ∀ n : Fin 512, aMask n.val ∉ excList := by
  decide +kernel

theorem decI : ∀ m : Fin 64, m.val ∉ excList → invM m.val ∉ excList := by
  decide +kernel

def w1L : List ℕ := [7,38,38,38,38,38,38,98,38,38,38,38,38,38,38,0,38,38,38,38,38,38,38,0,38,38,38,
  38,38,38,38,98,38,38,38,38,38,38,38,0,38,38,38,38,38,38,38,98,38,38,38,38,38,38,38,98,98,0,0,98,
  0,98,98,38]

def w2L : List ℕ := [7,38,13,140,19,98,273,98,37,36,5,132,48,96,17,0,22,6,24,12,18,66,272,0,84,68,
  20,4,80,64,16,66,11,40,9,136,3,34,257,0,161,160,129,128,33,32,1,96,266,10,264,8,258,2,256,34,84,
  0,0,20,0,68,80,0]

theorem decW : ∀ m : Fin 64, m.val ∉ excList →
    invM (prodM (aMask (w1L.getD m.val 0)) (prodM (aMask (w2L.getD m.val 0)) 1)) = m.val := by
  decide +kernel

theorem ech_good (n : ℕ) : ∀ B : Fin n → Bd, ∃ m, m < 64 ∧ Mt (Ech n B) m ∧ m ∉ excList := by
  induction n with
  | zero =>
    intro B
    rw [ech_zero]
    exact ⟨1, by norm_num, mt_one, by decide⟩
  | succ n ih =>
    intro B
    obtain ⟨m, hm, hM, hx⟩ := ih (fun i => B i.succ)
    obtain ⟨c, hc, hB⟩ := board_code (B 0)
    rw [ech_succ]
    have hA : Mt (Aset (B 0)) (aMask c) := hB ▸ mt_A c
    refine ⟨prodM (aMask c) m, prodM_lt _ _, mt_PS hA hM, ?_⟩
    have hac : aMask c < 64 := maskOf_lt 6 _ (by
      intro t ht
      simp only [List.mem_map] at ht
      obtain ⟨p, -, rfl⟩ := ht
      exact p.isLt)
    exact decK ⟨aMask c, hac⟩ (decG ⟨c, hc⟩) ⟨m, hm⟩ hx

theorem part1 (n : ℕ) (B : Fin n → Bd) : ¬ Exc {g : Pm | g.symm ∈ Ech n B} := by
  obtain ⟨m, hm, hM, hx⟩ := ech_good n B
  intro h
  exact decI ⟨m, hm⟩ hx (exc_to (mt_inv hM) (invM_lt m) h)

theorem part2 (S : Set Pm) (hS : ¬ Exc S) :
    ∃ B : Fin 2 → Bd, {g : Pm | g.symm ∈ Ech 2 B} = S := by
  obtain ⟨m, hm, hM⟩ := match_exists S
  have hx : m ∉ excList := fun h => hS (exc_of hM h)
  refine ⟨![boardOf (w1L.getD m 0), boardOf (w2L.getD m 0)], ?_⟩
  have hW : invM (prodM (aMask (w1L.getD m 0)) (prodM (aMask (w2L.getD m 0)) 1)) = m :=
    decW ⟨m, hm⟩ hx
  rw [← hW] at hM
  refine match_unique ?_ hM
  apply mt_inv
  rw [ech_succ, ech_succ, ech_zero]
  exact mt_PS (mt_A _) (mt_PS (mt_A _) mt_one)

end PEqualNP.Outside.L_lib_3161

theorem PEqualNP.Outside.L_lib_3161 : (let P := Equiv.Perm (Fin 3)
let Board := Fin 3 → Fin 3 → Bool
let even := fun (u : P) => u = 1 ∨ ∀ a : Fin 3, u a ≠ a
let exceptional := fun (S : Set P) =>
  ∃ u v : P, u ≠ v ∧ (even u ↔ even v) ∧ S = {g | g ≠ u ∧ g ≠ v}
let ends := fun (n : Nat) (B : Fin n → Board) =>
  {g : P | ∃ c : Fin (n + 1) → P,
    c 0 = 1 ∧ c (Fin.last n) = g.symm ∧
    ∀ (i : Fin n) (a b : Fin 3),
      B i a b = true → c i.castSucc a ≠ c i.succ b}
(∀ (n : Nat) (B : Fin n → Board), ¬ exceptional (ends n B)) ∧
  (∀ S : Set P, ¬ exceptional S → ∃ B : Fin 2 → Board, ends 2 B = S)) := by
  intro P Board even exceptional ends
  exact ⟨PEqualNP.Outside.L_lib_3161.part1, PEqualNP.Outside.L_lib_3161.part2⟩
