import Mathlib
import PEqualNP.Defs
import Mathlib

namespace PEqualNP.Outside.L_lib_2930

abbrev V {n : ℕ} (extra : Fin n → ℕ) := (i : Fin n) × Fin (extra i + 2)
abbrev W {n : ℕ} (extra : Fin n → ℕ) := (i : Fin n) → Fin (extra i + 2)

def full {n} {extra : Fin n → ℕ} (w : W extra) : Finset (V extra) :=
  Finset.univ.filter (fun v => w v.1 = v.2)

theorem mem_full {n} {extra : Fin n → ℕ} (w : W extra) (i : Fin n) (a : Fin (extra i + 2)) :
    (⟨i, a⟩ : V extra) ∈ full w ↔ w i = a := by
  simp [full]

theorem fits_full {n} {extra : Fin n → ℕ} (w : W extra) : ∀ v ∈ full w, w v.1 = v.2 := by
  intro v hv
  exact (Finset.mem_filter.mp hv).2

def submod {n} {extra : Fin n → ℕ} (f : Finset (V extra) → ℕ) : Prop :=
  ∀ X Y, f (X ∩ Y) + f (X ∪ Y) ≤ f X + f Y

theorem split_bound {n} {extra : Fin n → ℕ} {b : ℕ} {f : Finset (V extra) → ℕ} (hf : submod f)
    (conflict : ∀ S i (a a' : Fin (extra i + 2)), a ≠ a' → (⟨i, a⟩ : V extra) ∈ S →
      (⟨i, a'⟩ : V extra) ∈ S → b < f S)
    (p q : W extra)
    (B : Finset (W extra)) (hB : ∀ w ∈ B, ∀ i, w i = p i ∨ w i = q i) (ne : B.Nonempty)
    (cheap : ∀ w ∈ B, f (full w) ≤ b) :
    ∃ S, (∀ i a, (∀ w ∈ B, w i = a) → (⟨i, a⟩ : V extra) ∈ S) ∧ f S + B.card ≤ b + 1 := by
  classical
  induction B using Finset.strongInductionOn with
  | _ B ih =>
    obtain ⟨u, hu⟩ := ne
    by_cases same : ∀ w ∈ B, w = u
    · have eq : B = {u} := Finset.ext fun w => by
        simp only [Finset.mem_singleton]
        exact ⟨same w, fun h => h ▸ hu⟩
      refine ⟨full u, fun i a h => (mem_full u i a).2 (h u hu), ?_⟩
      simpa [eq] using Nat.add_le_add_right (cheap u hu) 1
    · push Not at same
      obtain ⟨v, hv, hdiff⟩ := same
      obtain ⟨i, hi⟩ : ∃ i, v i ≠ u i := by
        by_contra! h
        exact hdiff (funext h)
      let P (w : W extra) := w i = u i
      let L := B.filter P
      let R := B.filter (fun w => ¬ P w)
      have left := ih L (Finset.filter_ssubset.mpr ⟨v, hv, hi⟩)
        (fun w h => hB w (Finset.mem_filter.mp h).1)
        ⟨u, Finset.mem_filter.mpr ⟨hu, rfl⟩⟩
        (fun w h => cheap w (Finset.mem_filter.mp h).1)
      have right := ih R (Finset.filter_ssubset.mpr ⟨u, hu, fun h => h rfl⟩)
        (fun w h => hB w (Finset.mem_filter.mp h).1)
        ⟨v, Finset.mem_filter.mpr ⟨hv, hi⟩⟩
        (fun w h => cheap w (Finset.mem_filter.mp h).1)
      obtain ⟨X, hX, cX⟩ := left
      obtain ⟨Y, hY, cY⟩ := right
      have hx : (⟨i, u i⟩ : V extra) ∈ X := hX _ _ fun w hw => (Finset.mem_filter.mp hw).2
      have hy : (⟨i, v i⟩ : V extra) ∈ Y := by
        apply hY
        intro w hw
        have hw1 : w ∈ B := (Finset.mem_filter.mp hw).1
        have h : w i ≠ u i := (Finset.mem_filter.mp hw).2
        rcases hB w hw1 i with h1 | h1 <;> rcases hB u hu i with h2 | h2 <;>
          rcases hB v hv i with h3 | h3 <;>
          first
          | exact h1.trans h3.symm
          | exact absurd (h1.trans h2.symm) h
          | exact absurd (h3.trans h2.symm) hi
      have costly := conflict (X ∪ Y) i (u i) (v i) (Ne.symm hi) (Finset.mem_union_left _ hx)
        (Finset.mem_union_right _ hy)
      have hsub := hf X Y
      have counts : L.card + R.card = B.card := Finset.card_filter_add_card_filter_not P
      refine ⟨X ∩ Y, fun j a h => Finset.mem_inter.mpr ⟨hX j a (fun w hw =>
        h w (Finset.mem_filter.mp hw).1), hY j a (fun w hw => h w (Finset.mem_filter.mp hw).1)⟩, ?_⟩
      omega

theorem box_card {n} {extra : Fin n → ℕ} (p q : W extra) (hpq : ∀ i, p i ≠ q i) :
    (Finset.univ.filter (fun w : W extra => ∀ i, w i = p i ∨ w i = q i)).card = 2 ^ n := by
  have e : Finset.univ.filter (fun w : W extra => ∀ i, w i = p i ∨ w i = q i) =
      Finset.univ.image (fun β : Fin n → Bool => fun i => if β i then q i else p i) := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro h
      refine ⟨fun i => decide (w i = q i), ?_⟩
      funext i
      by_cases hq : w i = q i
      · simp [hq]
      · simp only [hq, decide_false, Bool.false_eq_true, ite_false]
        exact ((h i).resolve_right hq).symm
    · rintro ⟨β, rfl⟩ i
      by_cases hb : β i
      · right; simp [hb]
      · left; simp [hb]
  rw [e, Finset.card_image_of_injective]
  · simp
  · intro β β' h
    funext i
    have h' := congrFun h i
    cases hb : β i <;> cases hb' : β' i <;> simp only [hb, hb'] at h' ⊢
    · simp at h'
      exact absurd h' (hpq i)
    · simp at h'
      exact absurd h'.symm (hpq i)

def cnt {n} {extra : Fin n → ℕ} (T : Finset (W extra)) (p q : W extra) : ℕ :=
  (T.filter (fun w => ∀ i, w i = p i ∨ w i = q i)).card

theorem box_count {n k} {extra : Fin n → ℕ} (b : Fin k → ℕ)
    (F : Fin k → Finset (V extra) → ℕ) (sm : ∀ j, submod (F j))
    (recognize : ∀ S, (∃ j, F j S ≤ b j) ↔ ∃ w : W extra, ∀ v ∈ S, w v.1 = v.2)
    (total : (∑ j, (b j + 1)) = 2 ^ n)
    (p q : W extra) (hpq : ∀ i, p i ≠ q i) (j : Fin k) :
    cnt (Finset.univ.filter (fun w : W extra => F j (full w) ≤ b j)) p q = b j + 1 := by
  classical
  let T (j : Fin k) := Finset.univ.filter (fun w : W extra => F j (full w) ≤ b j)
  let Bx := Finset.univ.filter (fun w : W extra => ∀ i, w i = p i ∨ w i = q i)
  have bound (j : Fin k) : cnt (T j) p q ≤ b j + 1 := by
    unfold cnt
    by_cases ne : ((T j).filter (fun w => ∀ i, w i = p i ∨ w i = q i)).Nonempty
    · have conflict (S : Finset (V extra)) (i : Fin n) (a a' : Fin (extra i + 2)) (haa : a ≠ a')
          (hl : (⟨i, a⟩ : V extra) ∈ S) (hr : (⟨i, a'⟩ : V extra) ∈ S) : b j < F j S := by
        by_contra! small
        obtain ⟨w, hw⟩ := (recognize S).1 ⟨j, small⟩
        exact haa ((hw _ hl).symm.trans (hw _ hr))
      obtain ⟨S, -, hs⟩ := split_bound (sm j) conflict p q _
        (fun w hw => (Finset.mem_filter.mp hw).2) ne
        (fun w hw => (Finset.mem_filter.mp (Finset.mem_filter.mp hw).1).2)
      omega
    · simp [Finset.not_nonempty_iff_eq_empty.mp ne]
  have cover : Bx ⊆ Finset.univ.biUnion
      (fun j => (T j).filter (fun w => ∀ i, w i = p i ∨ w i = q i)) := by
    intro w hw
    obtain ⟨j, hj⟩ := (recognize (full w)).2 ⟨w, fits_full w⟩
    exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩, (Finset.mem_filter.mp hw).2⟩⟩
  have hBx : Bx.card = 2 ^ n := box_card p q hpq
  have le1 : 2 ^ n ≤ ∑ j, cnt (T j) p q := by
    rw [← hBx]
    exact (Finset.card_le_card cover).trans Finset.card_biUnion_le
  have le2 : ∑ j, cnt (T j) p q ≤ ∑ j, (b j + 1) := Finset.sum_le_sum (fun j _ => bound j)
  have eqs : ∑ j, cnt (T j) p q = ∑ j, (b j + 1) := by omega
  exact (Finset.sum_eq_sum_iff_of_le (fun j _ => bound j)).1 eqs j (Finset.mem_univ _)


theorem cnt_split {n} {extra : Fin n → ℕ} (T : Finset (W extra)) (p q : W extra) (i : Fin n)
    (h : p i ≠ q i) :
    cnt T p q = cnt T p (Function.update q i (p i)) + cnt T (Function.update p i (q i)) q := by
  unfold cnt
  rw [← Finset.card_filter_add_card_filter_not
    (s := T.filter (fun w => ∀ i, w i = p i ∨ w i = q i)) (fun w => w i = p i)]
  congr 1
  · congr 1
    ext w
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨⟨hT, hb⟩, he⟩
      refine ⟨hT, fun i' => ?_⟩
      by_cases hi : i' = i
      · subst hi; left; exact he
      · rw [Function.update_of_ne hi]; exact hb i'
    · rintro ⟨hT, hb⟩
      have he : w i = p i := by
        rcases hb i with h1 | h1
        · exact h1
        · rwa [Function.update_self] at h1
      refine ⟨⟨hT, fun i' => ?_⟩, he⟩
      by_cases hi : i' = i
      · subst hi; left; exact he
      · have := hb i'; rwa [Function.update_of_ne hi] at this
  · congr 1
    ext w
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨⟨hT, hb⟩, he⟩
      refine ⟨hT, fun i' => ?_⟩
      by_cases hi : i' = i
      · subst hi; left; rw [Function.update_self]; exact (hb i').resolve_left he
      · rw [Function.update_of_ne hi]; exact hb i'
    · rintro ⟨hT, hb⟩
      have he : w i = q i := by
        rcases hb i with h1 | h1
        · rwa [Function.update_self] at h1
        · exact h1
      refine ⟨⟨hT, fun i' => ?_⟩, fun h' => h (h'.symm.trans he)⟩
      by_cases hi : i' = i
      · subst hi; right; exact he
      · have := hb i'; rwa [Function.update_of_ne hi] at this

theorem three {m : ℕ} (hm : 0 < m) (a : Fin (m + 2)) :
    ∃ b d : Fin (m + 2), b ≠ a ∧ d ≠ a ∧ b ≠ d := by
  by_cases h0 : a.val = 0
  · refine ⟨⟨1, by omega⟩, ⟨2, by omega⟩, ?_, ?_, ?_⟩ <;> intro h <;>
      have := congrArg Fin.val h <;> simp only at this <;> omega
  · by_cases h1 : a.val = 1
    · refine ⟨⟨0, by omega⟩, ⟨2, by omega⟩, ?_, ?_, ?_⟩ <;> intro h <;>
        have := congrArg Fin.val h <;> simp only at this <;> omega
    · refine ⟨⟨0, by omega⟩, ⟨1, by omega⟩, ?_, ?_, ?_⟩ <;> intro h <;>
        have := congrArg Fin.val h <;> simp only at this <;> omega

theorem halve {n} {extra : Fin n → ℕ} (T : Finset (W extra)) (c : ℕ)
    (base : ∀ p q : W extra, (∀ i, p i ≠ q i) → cnt T p q = c)
    (D : Finset (Fin n)) (hD : ∀ i ∈ D, 0 < extra i) :
    ∀ p q : W extra, (∀ i, i ∈ D ↔ p i = q i) → 2 ^ D.card * cnt T p q = c := by
  induction D using Finset.induction_on with
  | empty =>
    intro p q h
    simp only [Finset.card_empty, pow_zero, one_mul]
    exact base p q (fun i e => by simpa using (h i).2 e)
  | insert i D hiD ih =>
    intro p q h
    have hDi : ∀ i' ∈ D, 0 < extra i' := fun i' hi' => hD i' (Finset.mem_insert_of_mem hi')
    have hpos : 0 < extra i := hD i (Finset.mem_insert_self _ _)
    have hpq : p i = q i := (h i).1 (Finset.mem_insert_self _ _)
    obtain ⟨b, d, hba, hda, hbd⟩ := three hpos (p i)
    let P (x : Fin (extra i + 2)) : W extra := Function.update p i x
    let Q (x : Fin (extra i + 2)) : W extra := Function.update q i x
    let G (x : Fin (extra i + 2)) := cnt T (P x) (Q x)
    have pair : ∀ x y, x ≠ y → 2 ^ D.card * (G x + G y) = c := by
      intro x y hxy
      have spec : ∀ i', i' ∈ D ↔ P x i' = Q y i' := by
        intro i'
        by_cases hi : i' = i
        · subst hi
          simp only [P, Q, Function.update_self]
          exact ⟨fun hm => absurd hm hiD, fun e => absurd e hxy⟩
        · simp only [P, Q, Function.update_of_ne hi]
          rw [← h i', Finset.mem_insert]
          exact ⟨fun hm => Or.inr hm, fun hm => hm.resolve_left hi⟩
      have key := ih hDi (P x) (Q y) spec
      have hsp := cnt_split T (P x) (Q y) i (by simp only [P, Q, Function.update_self]; exact hxy)
      have e1 : Function.update (Q y) i (P x i) = Q x := by
        simp only [P, Q, Function.update_self, Function.update_idem]
      have e2 : Function.update (P x) i (Q y i) = P y := by
        simp only [P, Q, Function.update_self, Function.update_idem]
      rw [e1, e2] at hsp
      rw [hsp] at key
      exact key
    have hGa : cnt T p q = G (p i) := by
      have e1 : P (p i) = p := Function.update_eq_self i p
      have e2 : Q (p i) = q := by
        simp only [Q]; rw [hpq]; exact Function.update_eq_self i q
      simp only [G, e1, e2]
    have h1 := pair (p i) b (Ne.symm hba)
    have h2 := pair (p i) d (Ne.symm hda)
    have h3 := pair b d hbd
    rw [Finset.card_insert_of_notMem hiD, hGa, pow_succ]
    rw [mul_add] at h1 h2 h3
    have : 2 ^ D.card * 2 * G (p i) = 2 ^ D.card * G (p i) + 2 ^ D.card * G (p i) := by ring
    omega

theorem necessary {n k} (extra : Fin n → ℕ) (b : Fin k → ℕ)
    (F : Fin k → Finset (V extra) → ℕ) (sm : ∀ j, submod (F j))
    (recognize : ∀ S, (∃ j, F j S ≤ b j) ↔ ∃ w : W extra, ∀ v ∈ S, w v.1 = v.2)
    (total : (∑ j, (b j + 1)) = 2 ^ n) (j : Fin k) :
    2 ^ (Finset.univ.filter (fun i : Fin n => 0 < extra i)).card ∣ (b j + 1) := by
  have base := box_count b F sm recognize total
  have key := halve (Finset.univ.filter (fun w : W extra => F j (full w) ≤ b j)) (b j + 1)
    (fun p q hpq => base p q hpq j) (Finset.univ.filter (fun i : Fin n => 0 < extra i))
    (fun i hi => (Finset.mem_filter.mp hi).2)
    (fun _ => ⟨0, by omega⟩)
    (fun i => if 0 < extra i then ⟨0, by omega⟩ else ⟨1, by omega⟩)
    (by
      intro i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hi : 0 < extra i
      · simp only [hi, if_true]
      · simp only [hi, ite_false, false_iff]
        intro e
        have := congrArg Fin.val e
        simp only at this
        omega)
  exact Dvd.intro _ key

def fib {n} {extra : Fin n → ℕ} (i : Fin n) (S : Finset (V extra)) : Finset (Fin (extra i + 2)) :=
  Finset.univ.filter (fun a => (⟨i, a⟩ : V extra) ∈ S)

theorem mem_fib {n} {extra : Fin n → ℕ} (i : Fin n) (S : Finset (V extra)) (a : Fin (extra i + 2)) :
    a ∈ fib i S ↔ (⟨i, a⟩ : V extra) ∈ S := by
  simp [fib]

theorem fib_inter {n} {extra : Fin n → ℕ} (i : Fin n) (X Y : Finset (V extra)) :
    fib i (X ∩ Y) = fib i X ∩ fib i Y := by
  ext a; simp only [mem_fib, Finset.mem_inter]

theorem fib_union {n} {extra : Fin n → ℕ} (i : Fin n) (X Y : Finset (V extra)) :
    fib i (X ∪ Y) = fib i X ∪ fib i Y := by
  ext a; simp only [mem_fib, Finset.mem_union]

theorem fib_mono {n} {extra : Fin n → ℕ} (i : Fin n) {X Y : Finset (V extra)} (h : X ⊆ Y) :
    fib i X ⊆ fib i Y := by
  intro a ha; rw [mem_fib] at ha ⊢; exact h ha

theorem fib_empty {n} {extra : Fin n → ℕ} (i : Fin n) : fib i (∅ : Finset (V extra)) = ∅ := by
  ext a; simp [mem_fib]

abbrev U {n : ℕ} (extra : Fin n → ℕ) := {i : Fin n // ¬ 0 < extra i} → Bool

def om {n} {extra : Fin n → ℕ} (u : U extra) : W extra :=
  fun i => if h : ¬ 0 < extra i then (if u ⟨i, h⟩ then ⟨1, by omega⟩ else ⟨0, by omega⟩)
    else ⟨0, by omega⟩

def fac {n} {extra : Fin n → ℕ} (u : U extra) (i : Fin n) (T : Finset (Fin (extra i + 2))) : ℕ :=
  if 0 < extra i then 2 - T.card else (if T ⊆ {om u i} then 1 else 0)

theorem fac_super {n} {extra : Fin n → ℕ} (u : U extra) (i : Fin n) (A B : Finset (Fin (extra i + 2))) :
    fac u i A + fac u i B ≤ fac u i (A ∩ B) + fac u i (A ∪ B) := by
  unfold fac
  by_cases hi : 0 < extra i
  · simp only [hi, if_true]
    have h1 := Finset.card_union_add_card_inter A B
    have h2 := Finset.card_le_card (Finset.inter_subset_left (s₁ := A) (s₂ := B))
    have h3 := Finset.card_le_card (Finset.inter_subset_right (s₁ := A) (s₂ := B))
    omega
  · simp only [hi, ite_false]
    by_cases hA : A ⊆ {om u i} <;> by_cases hB : B ⊆ {om u i}
    · have hI : A ∩ B ⊆ {om u i} := Finset.inter_subset_left.trans hA
      have hU : A ∪ B ⊆ {om u i} := Finset.union_subset hA hB
      simp only [hA, hB, hI, hU, if_true]; omega
    · have hI : A ∩ B ⊆ {om u i} := Finset.inter_subset_left.trans hA
      simp only [hA, hB, hI, if_true, ite_false]; omega
    · have hI : A ∩ B ⊆ {om u i} := Finset.inter_subset_right.trans hB
      simp only [hA, hB, hI, if_true, ite_false]; omega
    · simp only [hA, hB, ite_false]; omega

theorem fac_anti {n} {extra : Fin n → ℕ} (u : U extra) (i : Fin n) {A B : Finset (Fin (extra i + 2))}
    (h : A ⊆ B) : fac u i B ≤ fac u i A := by
  unfold fac
  by_cases hi : 0 < extra i
  · simp only [hi, if_true]
    have := Finset.card_le_card h
    omega
  · simp only [hi, ite_false]
    by_cases hB : B ⊆ {om u i}
    · simp only [hB, h.trans hB, if_true]; omega
    · simp only [hB, ite_false]; omega

theorem mul_super {a b c d a' b' c' d' : ℕ} (h1 : b + c ≤ a + d) (h2 : b' + c' ≤ a' + d')
    (hb : d ≤ b) (hc : d ≤ c) (hb' : d' ≤ b') (hc' : d' ≤ c') :
    b * b' + c * c' ≤ a * a' + d * d' := by
  obtain ⟨x, rfl⟩ := Nat.exists_eq_add_of_le hb
  obtain ⟨y, rfl⟩ := Nat.exists_eq_add_of_le hc
  obtain ⟨x', rfl⟩ := Nat.exists_eq_add_of_le hb'
  obtain ⟨y', rfl⟩ := Nat.exists_eq_add_of_le hc'
  obtain ⟨z, rfl⟩ : ∃ z, a = d + x + y + z := ⟨a - (d + x + y), by omega⟩
  obtain ⟨z', rfl⟩ : ∃ z, a' = d' + x' + y' + z := ⟨a' - (d' + x' + y'), by omega⟩
  have e : (d + x + y + z) * (d' + x' + y' + z') + d * d' = (d + x) * (d' + x') + (d + y) * (d' + y')
      + (d * z' + x * y' + x * z' + y * x' + y * z' + z * (d' + x' + y' + z')) := by ring
  rw [e]
  exact Nat.le_add_right _ _

theorem prod_super {ι β : Type*} [DecidableEq ι] [DecidableEq β] (h : ι → Finset β → ℕ)
    (hs : ∀ i X Y, h i X + h i Y ≤ h i (X ∩ Y) + h i (X ∪ Y))
    (ha : ∀ i X Y, X ⊆ Y → h i Y ≤ h i X) (D : Finset ι) :
    (∀ X Y, (∏ i ∈ D, h i X) + ∏ i ∈ D, h i Y ≤ (∏ i ∈ D, h i (X ∩ Y)) + ∏ i ∈ D, h i (X ∪ Y)) ∧
    (∀ X Y, X ⊆ Y → ∏ i ∈ D, h i Y ≤ ∏ i ∈ D, h i X) := by
  induction D using Finset.induction_on with
  | empty => simp
  | insert i D hiD ih =>
    obtain ⟨ih1, ih2⟩ := ih
    refine ⟨fun X Y => ?_, fun X Y hXY => ?_⟩
    · simp only [Finset.prod_insert hiD]
      exact mul_super (hs i X Y) (ih1 X Y) (ha i _ _ Finset.subset_union_left)
        (ha i _ _ Finset.subset_union_right) (ih2 _ _ Finset.subset_union_left)
        (ih2 _ _ Finset.subset_union_right)
    · simp only [Finset.prod_insert hiD]
      exact Nat.mul_le_mul (ha i X Y hXY) (ih2 X Y hXY)

def N {n} {extra : Fin n → ℕ} (u : U extra) (S : Finset (V extra)) : ℕ :=
  ∏ i, fac u i (fib i S)

theorem N_props {n} {extra : Fin n → ℕ} (u : U extra) :
    (∀ X Y, N u X + N u Y ≤ N u (X ∩ Y) + N u (X ∪ Y)) ∧ (∀ X Y, X ⊆ Y → N u Y ≤ N u X) := by
  have := prod_super (fun i (S : Finset (V extra)) => fac u i (fib i S))
    (fun i X Y => by
      simp only [fib_inter, fib_union]
      exact fac_super u i _ _)
    (fun i X Y h => fac_anti u i (fib_mono i h)) Finset.univ
  exact this

theorem N_empty {n} {extra : Fin n → ℕ} (u : U extra) :
    N u ∅ = 2 ^ (Finset.univ.filter (fun i : Fin n => 0 < extra i)).card := by
  unfold N
  simp only [fib_empty]
  unfold fac
  simp only [Finset.card_empty, Nat.sub_zero, Finset.empty_subset, if_true]
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]

theorem N_le {n} {extra : Fin n → ℕ} (u : U extra) (S : Finset (V extra)) :
    N u S ≤ 2 ^ (Finset.univ.filter (fun i : Fin n => 0 < extra i)).card := by
  rw [← N_empty u]
  exact (N_props u).2 _ _ (Finset.empty_subset _)

theorem N_sound {n} {extra : Fin n → ℕ} (u : U extra) (S : Finset (V extra)) (h : N u S ≠ 0) :
    ∃ w : W extra, ∀ v ∈ S, w v.1 = v.2 := by
  have hall : ∀ i, ∃ x, fib i S ⊆ {x} := by
    intro i
    have hi := Finset.prod_ne_zero_iff.mp h i (Finset.mem_univ _)
    unfold fac at hi
    by_cases hp : 0 < extra i
    · simp only [hp, if_true] at hi
      exact Finset.card_le_one_iff_subset_singleton.mp (by omega)
    · simp only [hp, ite_false] at hi
      by_cases hs : fib i S ⊆ {om u i}
      · exact ⟨_, hs⟩
      · simp only [hs, ite_false] at hi
        exact absurd rfl hi
  choose x hx using hall
  refine ⟨x, fun v hv => ?_⟩
  have : v.2 ∈ fib v.1 S := (mem_fib v.1 S v.2).2 hv
  exact (Finset.mem_singleton.mp (hx v.1 this)).symm

theorem N_complete {n} {extra : Fin n → ℕ} (S : Finset (V extra)) (w : W extra)
    (hw : ∀ v ∈ S, w v.1 = v.2) : ∃ u : U extra, N u S ≠ 0 := by
  refine ⟨fun i => decide ((w i.1).val = 1), ?_⟩
  apply Finset.prod_ne_zero_iff.mpr
  intro i _
  have hsub : fib i S ⊆ {w i} := by
    intro a ha
    rw [mem_fib] at ha
    exact Finset.mem_singleton.mpr (hw _ ha).symm
  unfold fac
  by_cases hp : 0 < extra i
  · simp only [hp, if_true]
    have := Finset.card_le_card hsub
    rw [Finset.card_singleton] at this
    omega
  · simp only [hp, ite_false]
    have hom : om (fun i => decide ((w i.1).val = 1)) i = w i := by
      unfold om
      rw [dif_pos hp]
      have hlt := (w i).isLt
      apply Fin.ext
      by_cases h1 : (w i).val = 1
      · simp only [h1, decide_true, if_true]
      · simp only [h1, decide_false, Bool.false_eq_true, ite_false]
        omega
    rw [hom]
    simp only [hsub, if_true]
    omega

theorem sufficient {n k} (extra : Fin n → ℕ) (b : Fin k → ℕ)
    (total : (∑ j, (b j + 1)) = 2 ^ n)
    (hdiv : ∀ j, 2 ^ (Finset.univ.filter (fun i : Fin n => 0 < extra i)).card ∣ (b j + 1)) :
    ∃ F : Fin k → Finset (V extra) → ℕ,
      (∀ j X Y, F j (X ∩ Y) + F j (X ∪ Y) ≤ F j X + F j Y) ∧
      ∀ S : Finset (V extra), (∃ j, F j S ≤ b j) ↔ ∃ w : W extra, ∀ v ∈ S, w v.1 = v.2 := by
  classical
  set s := (Finset.univ.filter (fun i : Fin n => 0 < extra i)).card with hs
  have hpos : 0 < 2 ^ s := by positivity
  set n0 := Fintype.card {i : Fin n // ¬ 0 < extra i} with hn0
  have hn : s + n0 = n := by
    rw [hs, hn0, Fintype.card_subtype]
    have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
      (fun i => 0 < extra i)
    simpa using this
  let Slots := (j : Fin k) × Fin ((b j + 1) / 2 ^ s)
  have hslots : Fintype.card Slots = 2 ^ n0 := by
    simp only [Slots, Fintype.card_sigma, Fintype.card_fin]
    apply Nat.eq_of_mul_eq_mul_right hpos
    rw [Finset.sum_mul]
    have : ∀ j : Fin k, (b j + 1) / 2 ^ s * 2 ^ s = b j + 1 := fun j => Nat.div_mul_cancel (hdiv j)
    simp only [this, total, ← hn, pow_add]
    ring
  have hU : Fintype.card (U extra) = 2 ^ n0 := by
    simp [U, hn0]
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := U extra) (β := Slots)
    (by rw [hU, hslots])
  have : Nonempty (U extra) := ⟨fun _ => false⟩
  let d : Slots → U extra := Function.invFun e
  have inv (a : U extra) : d (e a) = a := Function.leftInverse_invFun e.injective a
  let g (j : Fin k) (t : Fin ((b j + 1) / 2 ^ s)) : U extra := d ⟨j, t⟩
  have sum_le : ∀ j S, ∑ t, N (g j t) S ≤ b j + 1 := by
    intro j S
    calc ∑ t, N (g j t) S ≤ ∑ _t : Fin ((b j + 1) / 2 ^ s), 2 ^ s :=
          Finset.sum_le_sum (fun t _ => N_le _ _)
      _ = b j + 1 := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
          exact Nat.div_mul_cancel (hdiv j)
  refine ⟨fun j S => (b j + 1) - ∑ t, N (g j t) S, ?_, ?_⟩
  · intro j X Y
    have h1 := sum_le j X
    have h2 := sum_le j Y
    have h3 := sum_le j (X ∩ Y)
    have h4 := sum_le j (X ∪ Y)
    have hsup : ∑ t, N (g j t) X + ∑ t, N (g j t) Y ≤
        ∑ t, N (g j t) (X ∩ Y) + ∑ t, N (g j t) (X ∪ Y) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum (fun t _ => (N_props (g j t)).1 X Y)
    show (b j + 1) - ∑ t, N (g j t) (X ∩ Y) + ((b j + 1) - ∑ t, N (g j t) (X ∪ Y)) ≤
      (b j + 1) - ∑ t, N (g j t) X + ((b j + 1) - ∑ t, N (g j t) Y)
    omega
  · intro S
    constructor
    · rintro ⟨j, hj⟩
      change (b j + 1) - ∑ t, N (g j t) S ≤ b j at hj
      have hl := sum_le j S
      have hne : ∑ t, N (g j t) S ≠ 0 := by omega
      obtain ⟨t, -, ht⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
      exact N_sound _ S ht
    · rintro ⟨w, hw⟩
      obtain ⟨u, hu⟩ := N_complete S w hw
      refine ⟨(e u).1, ?_⟩
      have hg : g (e u).1 (e u).2 = u := inv u
      have hle : N (g (e u).1 (e u).2) S ≤ ∑ t, N (g (e u).1 t) S :=
        Finset.single_le_sum (f := fun t => N (g (e u).1 t) S) (fun _ _ => Nat.zero_le _)
          (Finset.mem_univ _)
      rw [hg] at hle
      have hl := sum_le (e u).1 S
      show (b (e u).1 + 1) - ∑ t, N (g (e u).1 t) S ≤ b (e u).1
      omega

theorem main (n k : ℕ) (extra : Fin n → ℕ) (b : Fin k → ℕ)
    (total : (∑ j, (b j + 1)) = 2 ^ n) :
    (∃ F : Fin k → Finset (V extra) → ℕ,
      (∀ j X Y, F j (X ∩ Y) + F j (X ∪ Y) ≤ F j X + F j Y) ∧
      ∀ S : Finset (V extra), (∃ j, F j S ≤ b j) ↔ ∃ w : W extra, ∀ v ∈ S, w v.1 = v.2) ↔
    ∀ j, 2 ^ (Finset.univ.filter (fun i : Fin n => 0 < extra i)).card ∣ (b j + 1) := by
  constructor
  · rintro ⟨F, sm, rec⟩ j
    exact necessary extra b F (fun j => sm j) rec total j
  · intro hdiv
    exact sufficient extra b total hdiv

end PEqualNP.Outside.L_lib_2930

theorem PEqualNP.Outside.L_lib_2930 : (∀ n k : Nat, ∀ (extra : Fin n → Nat) (b : Fin k → Nat),
  let V := (i : Fin n) × Fin (extra i + 2)
  let W := (i : Fin n) → Fin (extra i + 2)
  let s := (Finset.univ.filter (fun i : Fin n => 0 < extra i)).card
  (∑ j : Fin k, (b j + 1)) = 2^n →
    ((∃ F : Fin k → Finset V → Nat,
      (∀ j X Y, F j (X ∩ Y) + F j (X ∪ Y) ≤ F j X + F j Y) ∧
      ∀ S : Finset V, (∃ j, F j S ≤ b j) ↔ ∃ w : W, ∀ v ∈ S, w v.1 = v.2) ↔
    ∀ j, 2^s ∣ (b j + 1))) := by
  intro n k extra b V W s total
  exact PEqualNP.Outside.L_lib_2930.main n k extra b total
