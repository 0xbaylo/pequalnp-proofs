import Mathlib
import PEqualNP.Defs
import Mathlib

namespace PEqualNP.Outside.L_lib_2991

namespace Ladder

abbrev Word := Nat → Fin 3

def Up (a c : Fin 3) := (a.val + 1) % 3 = c.val

def Valid (b : Nat) (A : Word) := ∀ j < b, A j ≠ A (j+1)

noncomputable def pref (A : Word) (j : Nat) : Nat := by
  letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
  exact ((Finset.range j).filter (fun i => Up (A i) (A (i+1)))).card

noncomputable def options (b l : Nat) (A B : Word) : Finset Nat := by
  letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
  exact (Finset.range (l+1)).filter (fun t =>
    (((A 0).val : Int) + 2*(t : Int) - (l : Int)) % 3 = ((B 0).val : Int) ∧
    ∀ j ≤ b, 0 ≤ (t : Int) + (pref B j : Int) - (pref A j : Int) ∧
      (t : Int) + (pref B j : Int) - (pref A j : Int) ≤ (l : Int))

def Occurs (b l : Nat) (A B : Word) (t : Nat) : Prop :=
  ∃ f : Nat → Nat → Fin 3,
    (∀ j ≤ b, f 0 j = A j ∧ f l j = B j) ∧
    (∀ i < l, ∀ j ≤ b, f i j ≠ f (i+1) j) ∧ (∀ i ≤ l, ∀ j < b, f i j ≠ f i (j+1)) ∧
    pref (fun i => f i 0) l = t

lemma pref_zero (A : Word) : pref A 0 = 0 := by
  classical
  simp [pref]

lemma pref_succ (A : Word) (j : Nat) :
    pref A (j+1) = pref A j + (if ((A j).val + 1) % 3 = (A (j+1)).val then 1 else 0) := by
  classical
  by_cases h : Up (A j) (A (j+1))
  · have he : ((A j).val + 1) % 3 = (A (j+1)).val := h
    simp [pref, Finset.range_add_one, Finset.filter_insert, h, he]
  · have he : ¬ ((A j).val + 1) % 3 = (A (j+1)).val := h
    simp [pref, Finset.range_add_one, Finset.filter_insert, h, he]

def rise (a c : Fin 3) : Nat := if (a.val + 1) % 3 = c.val then 1 else 0

theorem square_rises : ∀ a b c d : Fin 3, a ≠ b → a ≠ c → b ≠ d → c ≠ d →
    rise a b + rise b d = rise a c + rise c d := by decide

theorem color_step : ∀ a c : Fin 3, a ≠ c →
    (((a.val : Int) + 2 * (rise a c : Int) - 1) % 3) = (c.val : Int) := by decide

theorem pref_add_rise (A : Nat → Fin 3) (j : Nat) :
    pref A (j+1) = pref A j + rise (A j) (A (j+1)) := pref_succ A j

theorem adjacent_row_rises (F G : Nat → Fin 3) (b : Nat)
    (hF : ∀ j < b, F j ≠ F (j+1)) (hG : ∀ j < b, G j ≠ G (j+1))
    (hFG : ∀ j ≤ b, F j ≠ G j) (j : Nat) (hj : j ≤ b) :
    pref F j + rise (F j) (G j) = rise (F 0) (G 0) + pref G j := by
  induction j with
  | zero => simp [pref]
  | succ j ih =>
    have hj' : j < b := by omega
    have ha := ih (by omega)
    have hb := square_rises (F j) (F (j+1)) (G j) (G (j+1))
      (hF j hj') (hFG j (by omega)) (hFG (j+1) hj) (hG j hj')
    rw [pref_add_rise F j, pref_add_rise G j]
    omega

theorem grid_rises (f : Nat → Nat → Fin 3) (b l : Nat)
    (hv : ∀ i < l, ∀ j ≤ b, f i j ≠ f (i+1) j)
    (hh : ∀ i ≤ l, ∀ j < b, f i j ≠ f i (j+1))
    (i j : Nat) (hi : i ≤ l) (hj : j ≤ b) :
    pref (f 0) j + pref (fun k => f k j) i =
      pref (fun k => f k 0) i + pref (f i) j := by
  induction i with
  | zero => simp [pref]
  | succ i ih =>
    have hi' : i < l := by omega
    have ha := ih (by omega)
    have hb := adjacent_row_rises (f i) (f (i+1)) b (hh i (by omega)) (hh _ hi) (hv i hi') j hj
    rw [pref_add_rise (fun k => f k j) i, pref_add_rise (fun k => f k 0) i]
    omega

theorem color_from_rises (F : Nat → Fin 3) (l : Nat) (hv : ∀ i < l, F i ≠ F (i+1)) :
    (((F 0).val : Int) + 2 * (pref F l : Int) - (l : Int)) % 3 = ((F l).val : Int) := by
  induction l with
  | zero =>
    have h := (F 0).isLt
    simp only [pref, Finset.range_zero, Finset.filter_empty, Finset.card_empty,
      Nat.cast_zero, mul_zero, add_zero, sub_zero]
    omega
  | succ l ih =>
    have ha := ih (fun i hi => hv i (by omega))
    have hb := color_step (F l) (F (l+1)) (hv l (by omega))
    rw [pref_add_rise]
    push_cast
    omega

theorem pref_congr (F G : Nat → Fin 3) (b : Nat) (h : ∀ j ≤ b, F j = G j) (j : Nat)
    (hj : j ≤ b) : pref F j = pref G j := by
  induction j with
  | zero => simp [pref]
  | succ j ih =>
    rw [pref_add_rise, pref_add_rise, ih (by omega), h j (by omega), h _ hj]

lemma pref_bounds (A : Word) {j b : Nat} (h : j ≤ b) :
    pref A j ≤ pref A b ∧ pref A b ≤ pref A j + (b-j) := by
  induction b, h using Nat.le_induction with
  | base => simp
  | succ b h ih =>
    rw [pref_succ]
    split <;> omega

theorem pref_le_length (F : Word) (j : Nat) : pref F j ≤ j := by
  simpa only [pref_zero, zero_add, Nat.sub_zero] using (pref_bounds F (Nat.zero_le j)).2

theorem necessary {b l : Nat} {A B : Word} (_ha : Valid b A) (_hb : Valid b B) {t : Nat}
    (ht : Occurs b l A B t) : t ∈ options b l A B := by
  classical
  obtain ⟨f, he, hv, hh, hcount⟩ := ht
  have h0 := he 0 (Nat.zero_le b)
  have hmod := color_from_rises (fun i => f i 0) l (fun i hi => hv i hi 0 (by omega))
  change (((f 0 0).val : Int) + 2 * (pref (fun i => f i 0) l : Int) - (l : Int)) % 3 =
    ((f l 0).val : Int) at hmod
  rw [h0.1, h0.2, hcount] at hmod
  have htbound := pref_le_length (fun i => f i 0) l
  rw [hcount] at htbound
  simp only [options, Finset.mem_filter, Finset.mem_range]
  refine ⟨by omega, hmod, ?_⟩
  intro j hj
  have grid := grid_rises f b l hv hh l j (le_refl l) hj
  rw [pref_congr (f 0) A b (fun k hk => (he k hk).1) j hj,
    pref_congr (f l) B b (fun k hk => (he k hk).2) j hj, hcount] at grid
  have hcol := pref_le_length (fun i => f i j) l
  omega

def color (x : Int) : Fin 3 := ⟨(x % 3).toNat, by omega⟩

theorem color_eq (x : Int) (a : Fin 3) : color x = a ↔ x % 3 = (a.val : Int) := by
  rw [Fin.ext_iff]
  change (x % 3).toNat = a.val ↔ _
  omega

theorem color_ne (x y : Int) (h : y = x + 1 ∨ y = x - 1) : color x ≠ color y := by
  intro hh
  have he := (color_eq x (color y)).mp hh
  have hy := (color_eq y (color y)).mp rfl
  omega

theorem color_up (x y : Int) (h : y = x + 1 ∨ y = x - 1) :
    Up (color x) (color y) ↔ y = x+1 := by
  unfold Up color
  change ((x % 3).toNat + 1) % 3 = (y % 3).toNat ↔ _
  omega

theorem recover_word (b : Nat) (A : Word) (ha : Valid b A) (x : Int)
    (hx : x % 3 = ((A 0).val : Int)) :
    ∀ j ≤ b, color (x + 2 * (pref A j : Int) - (j : Int)) = A j := by
  intro j
  induction j with
  | zero =>
    intro _
    simpa [pref, color_eq] using hx
  | succ j ih =>
    intro hj
    have h0 := (color_eq _ _).mp (ih (by omega))
    have hn : (A j).val ≠ (A (j+1)).val := fun e => ha j (by omega) (Fin.ext e)
    have ha0 := (A j).isLt
    have ha1 := (A (j+1)).isLt
    rw [color_eq, pref_succ]
    by_cases h : ((A j).val + 1) % 3 = (A (j+1)).val
    · simp only [h, ite_true, Nat.cast_succ]
      omega
    · simp only [h, ite_false, add_zero, Nat.cast_succ]
      omega

theorem sufficient {b l : Nat} {A B : Word} (ha : Valid b A) (hb : Valid b B)
    {t : Nat} (ht : t ∈ options b l A B) : Occurs b l A B t := by
  classical
  simp only [options, Finset.mem_filter] at ht
  obtain ⟨hrt, hres, hbox⟩ := ht
  have htl : t ≤ l := by simpa using Finset.mem_range.mp hrt
  let k (i j : Nat) : Int := min ((pref A j : Int) + i) ((t : Int) + pref B j)
  let z (i j : Nat) : Int := ((A 0).val : Int) + 2 * k i j - i - j
  let f (i j : Nat) := color (z i j)
  have pstep (w : Word) (j : Nat) :
      (pref w j : Int) ≤ pref w (j+1) ∧
      (pref w (j+1) : Int) ≤ (pref w j : Int) + 1 := by
    rw [pref_succ]
    split <;> push_cast <;> omega
  have vstep (i j : Nat) :
      z (i+1) j = z i j + 1 ∨ z (i+1) j = z i j - 1 := by
    dsimp [z, k]
    omega
  have hstep (i j : Nat) :
      z i (j+1) = z i j + 1 ∨ z i (j+1) = z i j - 1 := by
    have hp := pstep A j
    have hq := pstep B j
    dsimp [z, k]
    omega
  refine ⟨f, ?_, ?_, ?_, ?_⟩
  · intro j hj
    obtain ⟨hl, hu⟩ := hbox j hj
    have e0 : k 0 j = (pref A j : Int) := by dsimp [k]; omega
    have e1 : k l j = (t : Int) + pref B j := by dsimp [k]; omega
    constructor
    · change color (((A 0).val : Int) + 2 * k 0 j - 0 - j) = A j
      rw [e0, sub_zero]
      apply recover_word b A ha _ _ j hj
      have hh := (A 0).isLt
      omega
    · change color (((A 0).val : Int) + 2 * k l j - l - j) = B j
      rw [e1]
      convert recover_word b B hb _ hres j hj using 2; ring
  · intro i _ j _
    exact color_ne _ _ (vstep i j)
  · intro i _ j _
    exact color_ne _ _ (hstep i j)
  · have e (i : Nat) : Up (f i 0) (f (i+1) 0) ↔ i < t := by
      change Up (color (z i 0)) (color (z (i+1) 0)) ↔ _
      rw [color_up _ _ (vstep i 0)]
      simp only [z, k, pref_zero, Nat.cast_zero, zero_add, add_zero, sub_zero, Nat.cast_add,
        Nat.cast_one]
      omega
    unfold pref
    calc
      _ = (Finset.range t).card := by
        apply congrArg Finset.card
        ext i
        simp only [Finset.mem_filter, Finset.mem_range]
        rw [e]
        omega
      _ = _ := Finset.card_range _

def step (u v : Fin 3) : Int := if (u.val + 1) % 3 = v.val then 1 else -1

theorem steps_eq (A : Word) (h : Nat) :
    (∑ j ∈ Finset.range h, step (A j) (A (j+1))) = 2*(pref A h : Int) - h := by
  induction h with
  | zero => simp [pref_zero]
  | succ h ih =>
    rw [Finset.sum_range_succ, ih, pref_succ]
    by_cases h' : ((A h).val + 1) % 3 = (A (h+1)).val <;> simp [step, h'] <;> omega

theorem local_iff {A B : Word} {H t : Nat} (ha : Valid 1 A) (hb : Valid 1 B) :
    Occurs 1 H A B t ↔ t ≤ H ∧
      (((A 0).val : Int) + 2*(t : Int) - H) % 3 = (B 0).val ∧
      0 ≤ (t : Int) + pref B 1 - pref A 1 ∧ (t : Int) + pref B 1 - pref A 1 ≤ H := by
  classical
  constructor
  · intro h
    have h' := necessary ha hb h
    simp only [options, Finset.mem_filter, Finset.mem_range] at h'
    exact ⟨by omega, h'.2.1, h'.2.2 1 le_rfl⟩
  · rintro ⟨hl, hmod, hb0, hb1⟩
    apply sufficient ha hb
    simp only [options, Finset.mem_filter, Finset.mem_range]
    refine ⟨by omega, hmod, ?_⟩
    intro j hj
    interval_cases j
    · simp only [pref_zero, Nat.cast_zero, add_zero, sub_zero]
      omega
    · exact ⟨hb0,hb1⟩

end Ladder

abbrev Row := Nat → Fin 3
abbrev Marks := Fin 4 → Nat → Fin 3
abbrev Frame := Nat → Row

def bot (H : Nat → Nat) (i : Nat) := 1 + ∑ j ∈ Finset.range i, (H j + 1)
def markX (i : Fin 4) := if i.val < 2 then i.val else i.val+1
def markY (n : Nat) (H : Nat → Nat) (j : Nat) :=
  if j = 0 then 0 else if j = 2*n+1 then bot H n else
    bot H ((j-1)/2) + (if j % 2=0 then H ((j-1)/2) else 0)
def liveAt (n : Nat) (H : Nat → Nat) (x y : Nat) :=
  ∀ i < n, ¬ (x = 2 ∧ bot H i < y ∧ y < bot H i+H i)

def leftRail (r : Row) : Ladder.Word := fun j => r (1-j)
def rightRail (r : Row) : Ladder.Word := fun j => r (3+j)
def crossRow (r : Row) : Int :=
  ∑ j ∈ Finset.range 2, Ladder.step (r (1+j)) (r (2+j))

def frameOK (n : Nat) (C : Marks) (R : Frame) : Prop :=
  (∀ j ≤ 2*n+1, ∀ x < 4, R j x ≠ R j (x+1)) ∧
  (∀ i ≤ n, ∀ x ≤ 4, R (2*i) x ≠ R (2*i+1) x) ∧
  (∀ i : Fin 4, ∀ j ≤ 2*n+1, R j (markX i) = C i j)

def holeWind (H : Nat) (a b : Row) (w : Int) : Prop :=
  ∃ l r : Nat, Ladder.Occurs 1 H (leftRail a) (leftRail b) l ∧
    Ladder.Occurs 1 H (rightRail a) (rightRail b) r ∧
    crossRow a - crossRow b + 2*((r : Int)-l) = 6*w

def modelFits (n : Nat) (M H : Nat → Nat) (C : Marks) (z : Nat → Int) : Prop :=
  ∃ R : Frame, frameOK n C R ∧ ∃ shift : Int, ∀ i < n, ∃ w : Int,
    (w-z i) % (M i : Int) = shift % (M i : Int) ∧
    holeWind (H i) (R (2*i+1)) (R (2*i+2)) w

def physicalFits (n : Nat) (M H : Nat → Nat) (C : Marks) (z : Nat → Int) : Prop :=
  ∃ f : Nat → Nat → Fin 3,
    (∀ x ≤ 4, ∀ y ≤ bot H n, liveAt n H x y →
      (x < 4 → liveAt n H (x+1) y → f x y ≠ f (x+1) y) ∧
      (y < bot H n → liveAt n H x (y+1) → f x y ≠ f x (y+1))) ∧
    (∀ i : Fin 4, ∀ j ≤ 2*n+1, f (markX i) (markY n H j) = C i j) ∧
    ∃ shift : Int, ∀ i < n, ∃ w : Int,
      (w-z i) % (M i : Int) = shift % (M i : Int) ∧
      (∑ j ∈ Finset.range 2, (Ladder.step (f (1+j) (bot H i)) (f (2+j) (bot H i)) -
        Ladder.step (f (1+j) (bot H i+H i)) (f (2+j) (bot H i+H i)))) +
      (∑ j ∈ Finset.range (H i), (Ladder.step (f 3 (bot H i+j)) (f 3 (bot H i+j+1)) -
        Ladder.step (f 1 (bot H i+j)) (f 1 (bot H i+j+1)))) = 6*w

theorem railValid {a : Row} (ha : ∀ x < 4, a x ≠ a (x+1)) :
    Ladder.Valid 1 (leftRail a) ∧ Ladder.Valid 1 (rightRail a) := by
  constructor <;> intro j hj <;> have h0 : j = 0 := by omega
  · subst j
    exact (ha 0 (by decide)).symm
  · subst j
    exact ha 3 (by decide)

theorem cross_eq (a : Row) :
    crossRow a = Ladder.step (a 1) (a 2) + Ladder.step (a 2) (a 3) := by
  simp [crossRow, Finset.sum_range_succ]

namespace Geometry

theorem bot_zero (H : Nat → Nat) : bot H 0 = 1 := by simp [bot]

theorem bot_next (H : Nat → Nat) (i : Nat) :
    bot H (i+1) = bot H i + H i + 1 := by
  simp only [bot, Finset.sum_range_succ]
  omega

theorem bot_mono (H : Nat → Nat) : StrictMono (bot H) :=
  strictMono_nat_of_lt_succ fun i => by rw [bot_next]; omega

theorem bot_pos (H : Nat → Nat) (i : Nat) : 0 < bot H i := by
  have h := (bot_mono H).monotone (Nat.zero_le i)
  rw [bot_zero] at h
  omega

theorem between {H : Nat → Nat} {i j : Nat} (h : i < j) :
    bot H i + H i < bot H j := by
  have b := (bot_mono H).monotone (Nat.succ_le_iff.mpr h)
  rw [bot_next] at b
  omega

def owns (H : Nat → Nat) (n y i : Nat) :=
  i < n ∧ bot H i ≤ y ∧ y ≤ bot H i + H i

theorem own_unique {H : Nat → Nat} {n y i j : Nat} (a : owns H n y i)
    (b : owns H n y j) : i = j := by
  rcases a with ⟨_,al,ar⟩
  rcases b with ⟨_,bl,br⟩
  rcases lt_trichotomy i j with h | h | h
  · have := between (H := H) h
    omega
  · exact h
  · have := between (H := H) h
    omega

theorem own_exists {H : Nat → Nat} {n y : Nat} (lo : 0 < y) (hi : y < bot H n) :
    ∃ i, owns H n y i := by
  induction n with
  | zero => rw [bot_zero] at hi; omega
  | succ n ih =>
    by_cases hy : y < bot H n
    · obtain ⟨i,il,a,b⟩ := ih hy
      exact ⟨i,by omega,a,b⟩
    · rw [bot_next] at hi
      exact ⟨n,by omega,by omega,by omega⟩

noncomputable def assemble (H : Nat → Nat) (n : Nat) (lower upper : Nat → Fin 3)
    (slab : Nat → Nat → Nat → Fin 3) (x y : Nat) : Fin 3 := by
  classical
  exact if h : ∃ i, owns H n y i then slab h.choose x (y - bot H h.choose)
    else if y = 0 then lower x else upper x

theorem assemble_on {H : Nat → Nat} {n i k : Nat} (hi : i < n) (hk : k ≤ H i)
    (lower upper : Nat → Fin 3) (slab : Nat → Nat → Nat → Fin 3) (x : Nat) :
    assemble H n lower upper slab x (bot H i+k) = slab i x k := by
  classical
  have ow : owns H n (bot H i+k) i := ⟨hi,by omega,by omega⟩
  have ex : ∃ j, owns H n (bot H i+k) j := ⟨i,ow⟩
  have eq := own_unique ex.choose_spec ow
  simp [assemble,ex,eq]

theorem assemble_zero (H : Nat → Nat) (n : Nat) (lower upper : Nat → Fin 3)
    (slab : Nat → Nat → Nat → Fin 3) (x : Nat) : assemble H n lower upper slab x 0 = lower x := by
  classical
  have no : ¬ ∃ i, owns H n 0 i := by
    rintro ⟨i,_,le,_⟩
    have := bot_pos H i
    omega
  simp [assemble,no]

theorem assemble_end (H : Nat → Nat) (n : Nat) (lower upper : Nat → Fin 3)
    (slab : Nat → Nat → Nat → Fin 3) (x : Nat) :
    assemble H n lower upper slab x (bot H n) = upper x := by
  classical
  have no : ¬ ∃ i, owns H n (bot H n) i := by
    rintro ⟨i,il,_,le⟩
    have := between (H := H) il
    omega
  simp [assemble,no,Nat.ne_of_gt (bot_pos H n)]

theorem mark_lo (n : Nat) (H : Nat → Nat) : markY n H 0 = 0 := by simp [markY]
theorem mark_hi (n : Nat) (H : Nat → Nat) : markY n H (2*n+1) = bot H n := by
  simp [markY]
theorem mark_bottom {n i : Nat} (H : Nat → Nat) (hi : i<n) :
    markY n H (2*i+1) = bot H i := by
  have h₀ : 2*i+1 ≠ 0 := by omega
  have h₁ : 2*i+1 ≠ 2*n+1 := by omega
  have h₂ : (2*i+1-1)/2 = i := by omega
  have h₃ : (2*i+1)%2 ≠ 0 := by omega
  simp only [markY, ite_eq_right h₀, ite_eq_right h₁, h₂, ite_eq_right h₃, Nat.add_zero]
theorem mark_top {n i : Nat} (H : Nat → Nat) (_hi : i<n) :
    markY n H (2*i+2) = bot H i + H i := by
  have d : (2*i+2-1)/2 = i := by omega
  have h₀ : 2*i+2 ≠ 0 := by omega
  have h₁ : 2*i+2 ≠ 2*n+1 := by omega
  have h₂ : (2*i+2)%2 = 0 := by omega
  simp only [markY,ite_eq_right h₀,ite_eq_right h₁,d,h₂,ite_true]
theorem mark_bridge {n i : Nat} (H : Nat → Nat) (hi : i≤n) :
    markY n H (2*i+1) = markY n H (2*i)+1 := by
  cases i with
  | zero =>
    simp only [Nat.mul_zero, Nat.zero_add, mark_lo]
    by_cases e : n=0
    · subst n; simp [markY,bot_zero]
    · exact (mark_bottom H (show 0<n by omega)).trans (bot_zero H)
  | succ i =>
    have e : 2*(i+1) = 2*i+2 := by omega
    rw [e,mark_top H (by omega)]
    by_cases last : i+1=n
    · have hh : 2*i+2+1=2*n+1 := by omega
      rw [hh,mark_hi,← last,bot_next]
    · rw [← e,mark_bottom H (by omega),bot_next]

theorem uncut {n x y : Nat} {H : Nat → Nat} (hx : x≠2) : liveAt n H x y := by
  intro i _ h; exact hx h.1
theorem live_floor (n : Nat) (H : Nat → Nat) (x : Nat) : liveAt n H x 0 := by
  intro j _ h; omega
theorem live_end (n : Nat) (H : Nat → Nat) (x : Nat) : liveAt n H x (bot H n) := by
  intro j jn h
  have := between (H:=H) jn
  omega
theorem live_bottom {n i : Nat} (H : Nat → Nat) (x : Nat) : liveAt n H x (bot H i) := by
  intro j _ h
  by_cases e : j < i
  · have := between (H:=H) e
    omega
  · have b := (bot_mono H).monotone (show i≤j by omega)
    omega
theorem live_top {n i : Nat} (H : Nat → Nat) (x : Nat) : liveAt n H x (bot H i+H i) := by
  intro j _ h
  rcases lt_trichotomy j i with e|e|e
  · have := between (H:=H) e
    omega
  · subst j; omega
  · have := between (H:=H) e
    omega
theorem mark_cases {n j : Nat} (hj : j≤2*n+1) :
    j=0 ∨ j=2*n+1 ∨ ∃ i<n, j=2*i+1 ∨ j=2*i+2 := by
  by_cases z : j=0
  · exact Or.inl z
  by_cases last : j=2*n+1
  · exact Or.inr (Or.inl last)
  exact Or.inr (Or.inr ⟨(j-1)/2,by omega,by omega⟩)
theorem mark_live {n j : Nat} (H : Nat → Nat) (x : Nat) (hj : j≤2*n+1) :
    liveAt n H x (markY n H j) ∧ markY n H j ≤ bot H n := by
  rcases mark_cases hj with rfl|rfl|⟨i,il,rfl|rfl⟩
  · exact ⟨live_floor n H x,by simp [markY]⟩
  · rw [mark_hi]; exact ⟨live_end n H x,le_rfl⟩
  · rw [mark_bottom H il]
    exact ⟨live_bottom H x,(bot_mono H).monotone (by omega)⟩
  · rw [mark_top H il]
    exact ⟨live_top H x,Nat.le_of_lt (between il)⟩

def winding (f : Nat → Nat → Fin 3) (y h : Nat) : Int :=
    (∑ j ∈ Finset.range 2, (Ladder.step (f (1+j) y) (f (2+j) y) -
        Ladder.step (f (1+j) (y+h)) (f (2+j) (y+h)))) +
      (∑ j ∈ Finset.range h, (Ladder.step (f 3 (y+j)) (f 3 (y+j+1)) -
        Ladder.step (f 1 (y+j)) (f 1 (y+j+1))))

theorem winding_eq (f : Nat → Nat → Fin 3) (y h : Nat) :
    winding f y h = crossRow (fun x => f x y) - crossRow (fun x => f x (y+h)) +
    2*((Ladder.pref (fun j => f 3 (y+j)) h : Int) - Ladder.pref (fun j => f 1 (y+j)) h) := by
  simp only [winding, crossRow, Finset.sum_sub_distrib]
  have r := Ladder.steps_eq (fun j => f 3 (y+j)) h
  have l := Ladder.steps_eq (fun j => f 1 (y+j)) h
  simp only [← Nat.add_assoc] at r l
  omega

abbrev ProperGrid (n : Nat) (H : Nat → Nat) (f : Nat → Nat → Fin 3) :=
    ∀ x ≤ 4, ∀ y ≤ bot H n, liveAt n H x y →
      (x < 4 → liveAt n H (x+1) y → f x y ≠ f (x+1) y) ∧
      (y < bot H n → liveAt n H x (y+1) → f x y ≠ f x (y+1))

theorem physical_to_model {n : Nat} {M H : Nat → Nat} {C : Marks} {z : Nat → Int}
    (fit : physicalFits n M H C z) : modelFits n M H C z := by
  rcases fit with ⟨f, grid, marks, sh, winds⟩
  let R : Frame := fun j x => f x (markY n H j)
  refine ⟨R, ⟨?_, ?_, marks⟩, sh, ?_⟩
  · intro j hj x hx
    have a := mark_live H x hj
    exact (grid x (by omega) _ a.2 a.1).1 hx (mark_live H (x+1) hj).1
  · intro i hi x hx
    have p := mark_live H x (show 2*i ≤ 2*n+1 by omega)
    have q := mark_live H x (show 2*i+1 ≤ 2*n+1 by omega)
    have e := mark_bridge H hi
    dsimp [R]
    rw [e] at q ⊢
    exact (grid x hx _ p.2 p.1).2 (by omega) q.1
  · intro i hi
    obtain ⟨w,modulo,wind⟩ := winds i hi
    let y := bot H i
    have bound : y + H i < bot H n := between hi
    let l := fun j => f 1 (y+j)
    let r := fun j => f 3 (y+j)
    refine ⟨w,modulo,Ladder.pref l (H i),Ladder.pref r (H i),?_,?_,?_⟩
    · refine ⟨fun k j => f (1-j) (y+k), ?_, ?_, ?_, rfl⟩
      · intro j _
        simp [R,leftRail,y,mark_top H hi,mark_bottom H hi]
      · intro k hk j hj
        have h : 1-j ≠ 2 := by omega
        exact (grid (1-j) (by omega) (y+k) (by omega) (uncut h)).2 (by omega) (uncut h)
      · intro k hk j hj
        have je : j=0 := by omega
        subst j
        exact ((grid 0 (by decide) (y+k) (by omega) (uncut (by decide))).1 (by decide)
          (uncut (by decide))).symm
    · refine ⟨fun k j => f (3+j) (y+k), ?_, ?_, ?_, rfl⟩
      · intro j _
        simp [R,rightRail,y,mark_top H hi,mark_bottom H hi]
      · intro k hk j hj
        have h : 3+j ≠ 2 := by omega
        exact (grid (3+j) (by omega) (y+k) (by omega) (uncut h)).2 (by omega) (uncut h)
      · intro k hk j hj
        have je : j=0 := by omega
        subst j
        exact (grid 3 (by decide) (y+k) (by omega) (uncut (by decide))).1 (by decide)
          (uncut (by decide))
    · change winding f (bot H i) (H i) = 6*w at wind
      rw [winding_eq] at wind
      simpa only [R,mark_top H hi,mark_bottom H hi,l,r,y] using wind
structure Slab (h : Nat) (a b : Row) (w : Int) where
  F : Nat → Nat → Fin 3
  bot : ∀ x ≤ 4, F x 0 = a x
  top : ∀ x ≤ 4, F x h = b x
  hor : ∀ k ≤ h, ∀ x < 4, (x ≠ 1 ∧ x ≠ 2 ∨ k = 0 ∨ k = h) →
    F x k ≠ F (x+1) k
  ver : ∀ k < h, ∀ x ≤ 4, x ≠ 2 → F x k ≠ F x (k+1)
  wind : crossRow a - crossRow b +
    2*((Ladder.pref (F 3) h : Int)-Ladder.pref (F 1) h) = 6*w

theorem slab_of_wind {h : Nat} {a b : Row} {w : Int} (hp : 0 < h)
    (aval : ∀ x < 4, a x ≠ a (x+1)) (bval : ∀ x < 4, b x ≠ b (x+1))
    (hw : holeWind h a b w) : Nonempty (Slab h a b w) := by
  rcases hw with ⟨l,r,⟨L,le,lv,lh,lc⟩,⟨Q,qe,qv,qh,qc⟩,wind⟩
  let F : Nat → Nat → Fin 3 := fun x k =>
    match x with
    | 0 => L k 1
    | 1 => L k 0
    | 2 => if k=0 then a 2 else b 2
    | 3 => Q k 0
    | _ => Q k 1
  have bot' (x : Nat) (hx : x ≤ 4) : F x 0 = a x := by
    interval_cases x
    · exact (le 1 le_rfl).1
    · exact (le 0 (by decide)).1
    · simp [F]
    · exact (qe 0 (by decide)).1
    · exact (qe 1 le_rfl).1
  have top' (x : Nat) (hx : x ≤ 4) : F x h = b x := by
    interval_cases x
    · exact (le 1 le_rfl).2
    · exact (le 0 (by decide)).2
    · simp [F, Nat.ne_of_gt hp]
    · exact (qe 0 (by decide)).2
    · exact (qe 1 le_rfl).2
  refine ⟨⟨F,bot',top',?_,?_,?_⟩⟩
  · intro k hk x hx loc
    rcases loc with outer | rfl | rfl
    · have p : x = 0 ∨ x = 3 := by omega
      rcases p with rfl | rfl
      · exact (lh k hk 0 (by decide)).symm
      · exact qh k hk 0 (by decide)
    · rw [bot' x (by omega), bot' (x+1) (by omega)]
      exact aval x hx
    · rw [top' x (by omega), top' (x+1) (by omega)]
      exact bval x hx
  · intro k hk x hx outer
    have p : x = 0 ∨ x = 1 ∨ x = 3 ∨ x = 4 := by omega
    rcases p with rfl | rfl | rfl | rfl
    · exact lv k hk 1 le_rfl
    · exact lv k hk 0 (by decide)
    · exact qv k hk 0 (by decide)
    · exact qv k hk 1 le_rfl
  · change crossRow a - crossRow b +
      2*((Ladder.pref (fun k => Q k 0) h : Int)-Ladder.pref (fun k => L k 0) h) = 6*w
    rw [qc,lc]
    exact wind
theorem cross_agree {a b : Row} (eq : ∀ x ≤ 4, a x = b x) : crossRow a = crossRow b := by
  apply Finset.sum_congr rfl
  intro j hj
  have := Finset.mem_range.mp hj
  rw [eq (1+j) (by omega), eq (2+j) (by omega)]

theorem paste {n : Nat} {H : Nat → Nat} {R : Frame} {C : Marks} {w : Fin n → Int}
    (hn : 0 < n) (large : ∀ i<n, 2 ≤ H i) (fr : frameOK n C R)
    (S : ∀ i : Fin n, Slab (H i) (R (2*i.val+1)) (R (2*i.val+2)) (w i)) :
    ∃ f : Nat → Nat → Fin 3, ProperGrid n H f ∧
      (∀ j ≤ 2*n+1, ∀ x ≤ 4, f x (markY n H j) = R j x) ∧
      ∀ i : Fin n, winding f (bot H i) (H i) = 6*w i := by
  classical
  let all := fun (i x k : Nat) => if h : i < n then (S ⟨i,h⟩).F x k else 0
  let f := assemble H n (R 0) (R (2*n+1)) all
  have on (i : Nat) (hi : i < n) (k : Nat) (hk : k ≤ H i) (x : Nat) :
      f x (bot H i+k) = (S ⟨i,hi⟩).F x k := by
    simpa only [f,all,dite_eq_left hi] using assemble_on hi hk (R 0) (R (2*n+1)) all x
  have bound (j : Nat) (hj : j ≤ 2*n+1) (x : Nat) (hx : x ≤ 4) :
      f x (markY n H j) = R j x := by
    rcases mark_cases hj with rfl|rfl|⟨i,hi,rfl|rfl⟩
    · rw [mark_lo]; apply assemble_zero
    · rw [mark_hi]; apply assemble_end
    · rw [mark_bottom H hi]
      simpa only [Nat.add_zero] using (on i hi 0 (by omega) x).trans ((S ⟨i,hi⟩).bot x hx)
    · rw [mark_top H hi]
      exact (on i hi _ le_rfl x).trans ((S ⟨i,hi⟩).top x hx)
  have frameH (j : Nat) (hj : j ≤ 2*n+1) (x : Nat) (hx : x < 4) :
      f x (markY n H j) ≠ f (x+1) (markY n H j) := by
    rw [bound j hj x (by omega),bound j hj (x+1) (by omega)]
    exact fr.1 j hj x hx
  have frameV (i : Nat) (hi : i ≤ n) (x : Nat) (hx : x ≤ 4) :
      f x (markY n H (2*i)) ≠ f x (markY n H (2*i)+1) := by
    rw [← mark_bridge H hi,bound (2*i) (by omega) x hx,bound (2*i+1) (by omega) x hx]
    exact fr.2.1 i hi x hx
  refine ⟨f, ?_, bound, ?_⟩
  · intro x hx y hy live
    by_cases floor : y = 0
    · subst y
      constructor
      · intro lt _; exact frameH 0 (by omega) x lt
      · intro _ _; simpa only [Nat.mul_zero,mark_lo] using frameV 0 (by omega) x hx
    by_cases ceiling : y = bot H n
    · subst y
      constructor
      · intro lt _; simpa only [mark_hi] using frameH (2*n+1) le_rfl x lt
      · intro lt _; omega
    obtain ⟨i, hi, start, finish⟩ := own_exists (H:=H) (n:=n) (by omega : 0<y) (by omega)
    let k := y - bot H i
    have yp : y = bot H i+k := by dsimp [k]; omega
    have kh : k ≤ H i := by dsimp [k]; omega
    constructor
    · intro lt next
      have permitted : (x≠1 ∧ x≠2 ∨ k=0 ∨ k=H i) := by
        by_cases b : k = 0
        · tauto
        by_cases t : k = H i
        · tauto
        left
        constructor
        · intro e
          exact next i hi ⟨by omega,by omega,by omega⟩
        · intro e
          exact live i hi ⟨e,by omega,by omega⟩
      rw [yp,on i hi k kh x,on i hi k kh (x+1)]
      exact (S ⟨i,hi⟩).hor k kh x lt permitted
    · intro ylt next
      by_cases top : k = H i
      · have eq : y = markY n H (2*(i+1)) := by
          rw [show 2*(i+1) = 2*i+2 by omega,mark_top H hi,yp,top]
        rw [eq]
        exact frameV (i+1) (by omega) x hx
      · have notMid : x ≠ 2 := by
          intro e
          have sz := large i hi
          by_cases kz : k=0
          · exact next i hi ⟨e,by omega,by omega⟩
          · exact live i hi ⟨e,by omega,by omega⟩
        rw [yp, Nat.add_assoc, on i hi k kh x, on i hi (k+1) (by omega) x]
        exact (S ⟨i,hi⟩).ver k (show k < H i by omega) x hx notMid
  · intro i
    rw [winding_eq]
    have botEq : crossRow (fun x => f x (bot H i)) = crossRow (R (2*i.val+1)) :=
      cross_agree (fun x hx => by simpa only [mark_bottom H i.isLt] using bound (2*i.val+1) (by omega) x hx)
    have topEq : crossRow (fun x => f x (bot H i+H i)) = crossRow (R (2*i.val+2)) :=
      cross_agree (fun x hx => by simpa only [mark_top H i.isLt] using bound (2*i.val+2) (by omega) x hx)
    have pr (x : Nat) : Ladder.pref (fun j => f x (bot H i+j)) (H i) = Ladder.pref ((S i).F x) (H i) :=
      Ladder.pref_congr _ _ (H i) (fun j hj => on i.val i.isLt j hj x) (H i) le_rfl
    rw [botEq,topEq,pr 3,pr 1]
    exact (S i).wind
theorem model_to_physical {n : Nat} {M H : Nat → Nat} {C : Marks} {z : Nat → Int}
    (hn : 0 < n) (large : ∀ i<n, 2 ≤ H i) (fit : modelFits n M H C z) :
    physicalFits n M H C z := by
  classical
  rcases fit with ⟨R, fr, sh, spec⟩
  choose w congr wind using (fun i : Fin n => spec i.val i.isLt)
  let S (i : Fin n) := Classical.choice (slab_of_wind (by have := large i.val i.isLt; omega)
    (fr.1 (2*i.val+1) (by omega)) (fr.1 (2*i.val+2) (by omega)) (wind i))
  obtain ⟨f,grid,marks,windingAll⟩ := paste hn large fr S
  refine ⟨f,grid,?_,sh,?_⟩
  · intro i j hj
    exact (marks j hj _ (by fin_cases i <;> decide)).trans (fr.2.2 i j hj)
  · intro i hi
    exact ⟨w ⟨i,hi⟩,congr ⟨i,hi⟩,windingAll ⟨i,hi⟩⟩
end Geometry

theorem physical_iff_model {n : Nat} {M H : Nat → Nat} {C : Marks} {z : Nat → Int}
    (hn : 0 < n) (large : ∀ i<n, 2 ≤ H i) :
    physicalFits n M H C z ↔ modelFits n M H C z :=
  ⟨Geometry.physical_to_model,Geometry.model_to_physical hn large⟩
def fixedFrame (j x : Nat) : Fin 3 :=
  if j % 2 = 0 then (if x % 2 = 0 then 0 else 1)
  else (if x % 2 = 0 then 1 else 0)

def fixedMarks (u : Fin 4) (j : Nat) := fixedFrame j (markX u)

theorem fixedFrameOK (holes : Nat) : frameOK holes fixedMarks fixedFrame := by
  refine ⟨?_, ?_, fun _ _ _ => rfl⟩
  · intro j _ x _; by_cases a : j % 2 = 0 <;> by_cases b : x % 2 = 0 <;>
      simp [fixedFrame, a, b, show (x+1)%2 = (if x % 2=0 then 1 else 0) by split <;> omega]
  · intro i _ x _; by_cases a : x % 2 = 0 <;> simp [fixedFrame,a]

theorem railsFixed {A B : Ladder.Word} (a : Ladder.Valid 1 A) (b : Ladder.Valid 1 B)
    (a0 : A 0 = 0) (a1 : A 1 = 1) (b0 : B 0 = 1) (b1 : B 1 = 0) (n t : Nat) :
    Ladder.Occurs 1 (3*n) A B t ↔ ∃ k<n, t=2+3*k := by
  have hr (X : Ladder.Word) : Ladder.pref X 1 =
      if ((X 0).val+1)%3 = (X 1).val then 1 else 0 := by
    rw [show 1=0+1 by decide, Ladder.pref_succ, Ladder.pref_zero]
    split <;> rfl
  rw [Ladder.local_iff a b,hr,hr,a0,b0,a1,b1]
  norm_num
  constructor
  · rintro ⟨h1,h2,_⟩; exact ⟨t/3,by omega,by omega⟩
  · rintro ⟨k,hk,rfl⟩; push_cast; omega

theorem holeFixed {holes : Nat} {R : Frame} (ok : frameOK holes fixedMarks R)
    {i : Nat} (hi : i<holes) (n : Nat) (hn : 0<n) (w : Int) :
    holeWind (3*n) (R (2*i+1)) (R (2*i+2)) w ↔ -((n:Int)-1) ≤ w ∧ w ≤ (n:Int)-1 := by
  have pin (x : Fin 4) (j : Nat) (hj : j≤2*holes+1) := ok.2.2 x j hj
  have botv : R (2*i+1) 0 = 1 ∧ R (2*i+1) 1 = 0 ∧ R (2*i+1) 3 = 0 ∧ R (2*i+1) 4 = 1 := by
    refine ⟨?_,?_,?_,?_⟩
    all_goals first
      | simpa [fixedMarks,fixedFrame,markX] using pin 0 (2*i+1) (by omega)
      | simpa [fixedMarks,fixedFrame,markX] using pin 1 (2*i+1) (by omega)
      | simpa [fixedMarks,fixedFrame,markX] using pin 2 (2*i+1) (by omega)
      | simpa [fixedMarks,fixedFrame,markX] using pin 3 (2*i+1) (by omega)
  have topv : R (2*i+2) 0 = 0 ∧ R (2*i+2) 1 = 1 ∧ R (2*i+2) 3 = 1 ∧ R (2*i+2) 4 = 0 := by
    refine ⟨?_,?_,?_,?_⟩
    all_goals first
      | simpa [fixedMarks,fixedFrame,markX] using pin 0 (2*i+2) (by omega)
      | simpa [fixedMarks,fixedFrame,markX] using pin 1 (2*i+2) (by omega)
      | simpa [fixedMarks,fixedFrame,markX] using pin 2 (2*i+2) (by omega)
      | simpa [fixedMarks,fixedFrame,markX] using pin 3 (2*i+2) (by omega)
  rcases botv with ⟨a0,a1,a3,a4⟩
  rcases topv with ⟨b0,b1,b3,b4⟩
  have z (j : Nat) (hj : j≤2*holes+1) (eq : R j 3 = R j 1) : crossRow (R j)=0 := by
    rw [cross_eq,eq]
    have he := ok.1 j hj 1 (by decide)
    exact (show ∀ a b : Fin 3, a≠b → Ladder.step a b + Ladder.step b a = 0 by decide) _ _ he
  have cross₁ := z _ (by omega) (a3.trans a1.symm)
  have cross₂ := z _ (by omega) (b3.trans b1.symm)
  have a := railValid (ok.1 (2*i+1) (by omega))
  have b := railValid (ok.1 (2*i+2) (by omega))
  have left := railsFixed a.1 b.1 a1 a0 b1 b0 n
  have right := railsFixed a.2 b.2 a3 a4 b3 b4 n
  constructor
  · rintro ⟨l,r,hl,hr,eq⟩
    obtain ⟨u,hu,rfl⟩ := (left _).mp hl
    obtain ⟨v,hv,rfl⟩ := (right _).mp hr
    rw [cross₁,cross₂] at eq
    push_cast at eq
    omega
  · rintro ⟨lo,hi'⟩
    let u := (-w).toNat
    let v := w.toNat
    have hu : u<n := by dsimp [u]; omega
    have hv : v<n := by dsimp [v]; omega
    refine ⟨2+3*u,2+3*v,(left _).mpr ⟨u,hu,rfl⟩,(right _).mpr ⟨v,hv,rfl⟩,?_⟩
    rw [cross₁,cross₂]
    dsimp [u,v]
    omega

theorem modelAvoid (n holes : Nat) (hn : 0<n) (names : Nat → Nat)
    (bounds : ∀ i<holes, names i < 2*n) :
    modelFits holes (fun _ => 2*n) (fun _ => 3*n) fixedMarks (fun i => (n:Int)-names i) ↔
      ∃ t : Fin (2*n), ∀ i<holes, t.val ≠ names i := by
  have norm (v : Int) : (0 : Int) ≤ v % (2*(n:Int)) ∧ v % (2*(n:Int)) < 2*(n:Int) :=
    ⟨Int.emod_nonneg _ (by omega),Int.emod_lt_of_pos _ (by omega)⟩
  constructor
  · rintro ⟨R,ok,s,ws⟩
    let u := s % (2*(n:Int))
    have hb := norm s
    let t : Fin (2*n) := ⟨u.toNat,by dsimp [u]; omega⟩
    have et : (t.val : Int) = u := by dsimp [t,u]; omega
    refine ⟨t,?_⟩
    intro i hi he
    obtain ⟨w,eq,fit⟩ := ws i hi
    obtain ⟨lo,up⟩ := (holeFixed ok hi n hn w).mp fit
    push_cast at eq
    have m : w - (n - (names i:Int)) ≡ (names i : Int) [ZMOD 2*(n:Int)] := by
      change _ % _ = _ % _
      rw [eq,←he,et]
      simp [u]
    have m' := m.sub (Int.ModEq.refl (names i : Int))
    have zero : (w-(n:Int)) % (2*(n:Int)) = 0 := by
      simpa only [sub_sub_cancel, sub_self, Int.ModEq, Int.zero_emod,
        show w - (n - (names i:Int)) - names i = w-n by omega] using m'
    have pos : 0 ≤ w+(n:Int) := by omega
    have lt : w+(n:Int) < 2*(n:Int) := by omega
    have hcon : (w+(n:Int)) % (2*(n:Int)) = 0 := by
      rw [show w+(n:Int)=w-n+2*n by omega,Int.add_emod_right,zero]
    rw [Int.emod_eq_of_lt pos lt] at hcon
    omega
  · rintro ⟨t,avoid⟩
    refine ⟨fixedFrame,fixedFrameOK holes,t.val,?_⟩
    intro i hi
    let d : Int := (t.val:Int)-names i
    have dl : -(2*(n:Int)) < d ∧ d < 2*(n:Int) := by
      have := t.isLt; have := bounds i hi; dsimp [d]; omega
    have d0 : d ≠ 0 := by dsimp [d]; have := avoid i hi; omega
    let w := if d < 0 then (n:Int)+d else d-n
    refine ⟨w,?_,(holeFixed (fixedFrameOK holes) hi n hn w).mpr ?_⟩
    · push_cast
      dsimp [w,d]
      split
      · congr 1; omega
      · rw [show (t.val:Int)-names i-n-(n-names i) = t.val-2*n by omega, Int.sub_emod_right]
    · dsimp [w]; split <;> omega

noncomputable def actualFits (k holes : Nat) (names : Nat → Nat) : Prop := by
  letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
  let n := k+1
  let p := 2*n
  let h := 3*n
  let bottom := fun (i : Nat) => 1+i*(h+1)
  exact
    let Y := bottom holes
    let live := fun (x y : Nat) => ∀ i < holes, ¬ (x=2 ∧ bottom i < y ∧ y < bottom i+h)
    let step := fun (a b : Fin 3) => if (a.val+1) % 3 = b.val then (1 : Int) else -1
    let ok := fun (f : Fin 5 → Fin (Y+1) → Fin 3) (name : Nat → Nat) (t : Nat) =>
      let c := fun (x y : Nat) => f (Fin.ofNat 5 x) (Fin.ofNat (Y+1) y)
      (∀ x ≤ 4, ∀ y ≤ Y,
        (¬ live x y → c x y = 0) ∧
        (live x y → (x < 4 → live (x+1) y → c x y ≠ c (x+1) y) ∧
          (y < Y → live x (y+1) → c x y ≠ c x (y+1)))) ∧
      (∀ x ≤ 4, x ≠ 2 →
        let b : Fin 3 := if x=0 ∨ x=4 then 1 else 0
        let u : Fin 3 := if x=0 ∨ x=4 then 0 else 1
        c x 0 = u ∧ c x Y = b ∧ ∀ i < holes, c x (bottom i) = b ∧ c x (bottom i+h) = u) ∧
      (∀ i < holes,
        let y := bottom i
        let rise :=
          (∑ x ∈ Finset.range 2, (step (c (1+x) y) (c (2+x) y) -
            step (c (1+x) (y+h)) (c (2+x) (y+h)))) +
          (∑ j ∈ Finset.range h, (step (c 3 (y+j)) (c 3 (y+j+1)) -
            step (c 1 (y+j)) (c 1 (y+j+1))))
        rise % (6*(p : Int)) = (6*((n : Int) - (name i : Int) + (t : Int))) % (6*(p : Int)))
    ∃ (f : Fin 5 → Fin (Y+1) → Fin 3) (t : Fin p), ok f names t.val

def flat (h i : Nat) := 1+i*(h+1)

theorem flat_eq (h i : Nat) : bot (fun _ => h) i = flat h i := by
  simp [bot,flat]

def boundary (holes h : Nat) (f : Nat → Nat → Fin 3) : Prop :=
  ∀ x ≤ 4, x ≠ 2 →
    let b : Fin 3 := if x = 0 ∨ x = 4 then 1 else 0
    let u : Fin 3 := if x = 0 ∨ x = 4 then 0 else 1
    f x 0 = u ∧ f x (bot (fun _=>h) holes) = b ∧
    ∀ i < holes, f x (bot (fun _=>h) i) = b ∧ f x (bot (fun _=>h) i+h) = u

def PhysicalData (n holes : Nat) (names : Nat → Nat) (f : Nat → Nat → Fin 3)
    (t : Fin (2*n)) : Prop :=
  let h := fun _ : Nat => 3*n
  (∀ x≤4, ∀ y≤bot h holes,
    (¬ liveAt holes h x y → f x y=0) ∧
    (liveAt holes h x y →
      (x<4 → liveAt holes h (x+1) y → f x y ≠ f (x+1) y) ∧
      (y<bot h holes → liveAt holes h x (y+1) → f x y ≠ f x (y+1)))) ∧
  boundary holes (3*n) f ∧
  ∀ i<holes, Geometry.winding f (bot h i) (h i) % (6*((2*n:Nat):Int)) =
    (6*((n:Int)-names i+t.val)) % (6*((2*n:Nat):Int))

def dataAtY (n holes : Nat) (names : Nat → Nat) (Y : Nat) : Prop :=
  ∃ f : Fin 5 → Fin (Y+1) → Fin 3, ∃ t : Fin (2*n),
    PhysicalData n holes names (fun x y => f (Fin.ofNat 5 x) (Fin.ofNat (Y+1) y)) t

def finiteData (n holes : Nat) (names : Nat → Nat) : Prop :=
  dataAtY n holes names (bot (fun _=>3*n) holes)

theorem actual_eq (k holes : Nat) (names : Nat → Nat) :
    actualFits k holes names ↔ finiteData (k+1) holes names := by
  unfold finiteData
  rw [flat_eq]
  unfold dataAtY actualFits PhysicalData boundary Geometry.winding liveAt
  simp only [flat_eq,flat,Ladder.step]
  congr!

theorem boundaryMarks {holes h : Nat} {f : Nat → Nat → Fin 3} :
    boundary holes h f ↔ ∀ u : Fin 4, ∀ j≤2*holes+1,
      f (markX u) (markY holes (fun _=>h) j) = fixedMarks u j := by
  let H := fun _ : Nat => h
  constructor
  · intro m u j hj
    have hx : markX u ≤ 4 := by fin_cases u <;> decide
    have hn : markX u ≠ 2 := by fin_cases u <;> decide
    obtain ⟨a,b,c⟩ := m _ hx hn
    rcases Geometry.mark_cases hj with rfl|rfl|⟨i,hi,rfl|rfl⟩
    · rw [Geometry.mark_lo]; fin_cases u <;> simpa [fixedMarks,fixedFrame,markX] using a
    · rw [Geometry.mark_hi]; fin_cases u <;> simpa [fixedMarks,fixedFrame,markX] using b
    · rw [Geometry.mark_bottom _ hi]
      have v := (c i hi).1
      fin_cases u <;> simpa [fixedMarks,fixedFrame,markX] using v
    · rw [Geometry.mark_top _ hi]
      have v := (c i hi).2
      fin_cases u <;> simpa [fixedMarks,fixedFrame,markX] using v
  · intro m x hx hne
    obtain ⟨u,hu⟩ : ∃ u : Fin 4, markX u=x := by
      interval_cases x
      · exact ⟨0,rfl⟩
      · exact ⟨1,rfl⟩
      · contradiction
      · exact ⟨2,rfl⟩
      · exact ⟨3,rfl⟩
    subst x
    have a := m u 0 (by omega)
    have b := m u (2*holes+1) le_rfl
    rw [Geometry.mark_lo] at a
    rw [Geometry.mark_hi] at b
    refine ⟨?_,?_,?_⟩
    · fin_cases u <;> simpa [fixedMarks,fixedFrame,markX] using a
    · fin_cases u <;> simpa [fixedMarks,fixedFrame,markX] using b
    · intro i hi
      have c := m u (2*i+1) (by omega)
      have d := m u (2*i+2) (by omega)
      rw [Geometry.mark_bottom _ hi] at c
      rw [Geometry.mark_top _ hi] at d
      constructor
      · fin_cases u <;> simpa [fixedMarks,fixedFrame,markX] using c
      · fin_cases u <;> simpa [fixedMarks,fixedFrame,markX] using d

theorem winding_congr_live {holes h : Nat} {f g : Nat → Nat → Fin 3}
    (eq : ∀ x≤4, ∀ y≤bot (fun _=>h) holes, liveAt holes (fun _=>h) x y → f x y=g x y)
    {i : Nat} (hi : i<holes) :
    Geometry.winding f (bot (fun _=>h) i) h = Geometry.winding g (bot (fun _=>h) i) h := by
  let H := fun _ : Nat => h
  have bound := Geometry.between (H:=H) hi
  change bot H i + h < bot H holes at bound
  let y := bot H i
  have atB (x : Nat) (hx : x≤4) : f x y = g x y := eq x hx y (by change _ ≤ bot H holes; dsimp [y]; omega) (Geometry.live_bottom H x)
  have atT (x : Nat) (hx : x≤4) : f x (y+h) = g x (y+h) := eq x hx _ (by change _ ≤ bot H holes; dsimp [y]; omega) (Geometry.live_top H x)
  have atR (x : Nat) (hx : x≤4) (hn : x≠2) (j : Nat) (hj : j≤h) :
      f x (y+j) = g x (y+j) := eq x hx _ (by change _ ≤ bot H holes; dsimp [y]; omega) (Geometry.uncut hn)
  unfold Geometry.winding
  congr 1
  · apply Finset.sum_congr rfl; intro x hx
    have xx := Finset.mem_range.mp hx
    change Ladder.step (f (1+x) y) (f (2+x) y) - Ladder.step (f (1+x) (y+h)) (f (2+x) (y+h)) = _
    rw [atB _ (by omega),atB _ (by omega),atT _ (by omega),atT _ (by omega)]
  · apply Finset.sum_congr rfl; intro j hj
    have jj := Finset.mem_range.mp hj
    change Ladder.step (f 3 (y+j)) (f 3 (y+j+1)) - Ladder.step (f 1 (y+j)) (f 1 (y+j+1)) = _
    rw [show y+j+1=y+(j+1) by omega]
    rw [atR 3 (by decide) (by decide) j (by omega),atR 3 (by decide) (by decide) (j+1) (by omega),
      atR 1 (by decide) (by decide) j (by omega),atR 1 (by decide) (by decide) (j+1) (by omega)]

theorem sixCongr (v z t m : Int) :
    v % (6*m) = (6*(z+t)) % (6*m) ↔ ∃ w : Int, (w-z) % m = t % m ∧ v=6*w := by
  constructor
  · intro h
    obtain ⟨q,hq⟩ := Int.modEq_iff_dvd.mp (show v ≡ 6*(z+t) [ZMOD 6*m] from h)
    refine ⟨z+t-m*q,?_,by linarith [show 6*m*q=6*(m*q) by ring]⟩
    apply Int.modEq_iff_dvd.mpr
    exact ⟨q,by ring⟩
  · rintro ⟨w,hm,rfl⟩
    have ha := (show w-z ≡ t [ZMOD m] from hm).add (Int.ModEq.refl z)
    have hb : w ≡ z+t [ZMOD m] := by simpa [add_comm t z] using ha
    exact hb.mul_left'

theorem finitePhysical (n holes : Nat) (hn : 0<n) (names : Nat → Nat) :
    finiteData n holes names ↔
    physicalFits holes (fun _=>2*n) (fun _=>3*n) fixedMarks (fun i=>(n:Int)-names i) := by
  classical
  let H := fun _ : Nat => 3*n
  let Y := bot H holes
  constructor
  · rintro ⟨f,t,grid,mark,winds⟩
    refine ⟨fun x y => f (Fin.ofNat 5 x) (Fin.ofNat (Y+1) y),?_,boundaryMarks.mp mark,(t.val:Int),?_⟩
    · intro x hx y hy; exact (grid x hx y hy).2
    · intro i hi
      exact (sixCongr _ _ _ _).mp (winds i hi)
  · rintro ⟨f,grid,marks,s,winds⟩
    let c (x : Fin 5) (y : Fin (Y+1)) := if liveAt holes H x.val y.val then f x.val y.val else 0
    let d (x y : Nat) := c (Fin.ofNat 5 x) (Fin.ofNat (Y+1) y)
    have eval (x : Nat) (hx : x≤4) (y : Nat) (hy : y≤Y) :
        d x y = if liveAt holes H x y then f x y else 0 := by
      dsimp [d,c,Fin.ofNat]
      simp only [Nat.mod_eq_of_lt (show x<5 by omega),Nat.mod_eq_of_lt (show y<Y+1 by omega)]
    have el (x : Nat) (hx : x≤4) (y : Nat) (hy : y≤Y) (hl : liveAt holes H x y) :
        d x y = f x y := by rw [eval x hx y hy,ite_eq_left hl]
    let m : Int := ((2*n : Nat) : Int)
    have hm : 0 < m := by dsimp [m]; omega
    have lo := Int.emod_nonneg s (by omega : m ≠ 0)
    have hi := Int.emod_lt_of_pos s hm
    let t : Fin (2*n) := ⟨(s % m).toNat,by dsimp [m] at *; omega⟩
    have et : (t.val:Int) = s % m := by dsimp [t]; omega
    refine ⟨c,t,?_,boundaryMarks.mpr ?_,?_⟩
    · intro x hx y hy
      change (¬liveAt holes H x y → d x y = 0) ∧ _
      refine ⟨fun h => by rw [eval x hx y hy,ite_eq_right h],?_⟩
      intro l
      have tgrid := grid x hx y hy l
      change (x<4 → liveAt holes H (x+1) y → d x y ≠ d (x+1) y) ∧
        (y<Y → liveAt holes H x (y+1) → d x y ≠ d x (y+1))
      constructor
      · intro b c'
        rw [el _ hx _ hy l, el _ (by omega) _ hy c']; exact tgrid.1 b c'
      · intro b c'
        rw [el _ hx _ hy l,el _ hx _ (by omega) c']; exact tgrid.2 b c'
    · intro u j hj
      have hv := Geometry.mark_live H (markX u) hj
      change d (markX u) (markY holes H j) = fixedMarks u j
      rw [el _ (by fin_cases u <;> decide) _ hv.2 hv.1]
      exact marks u j hj
    · intro i ih
      change Geometry.winding d (bot H i) (H i) % (6*m) = (6*((n:Int)-names i+t.val)) % (6*m)
      rw [winding_congr_live (h:=3*n) el ih]
      obtain ⟨w,mod,wind⟩ := winds i ih
      apply (sixCongr _ _ _ _).mpr
      refine ⟨w,?_,wind⟩
      rw [et,Int.emod_emod]
      exact mod

theorem actualFits_iff (k holes : Nat) (hn : 0<holes) (names : Nat → Nat)
    (bounds : ∀ i<holes, names i < 2*(k+1)) :
    actualFits k holes names ↔ ∃ t : Fin (2*(k+1)), ∀ i<holes, t.val ≠ names i := by
  rw [actual_eq,finitePhysical _ _ (by omega),physical_iff_model hn (by intros; omega)]
  exact modelAvoid _ _ (by omega) names bounds

end PEqualNP.Outside.L_lib_2991

namespace PEqualNP.Outside.L_lib_2991
abbrev sz (k : Nat) := 2*(k+1)
def phys (k : Nat) (x : Fin (sz k) → Fin (sz k)) := actualFits k (sz k) (fun i => (x (Fin.ofNat (sz k) i)).val)
theorem physIff (k) (x : Fin (sz k) → Fin (sz k)) :
    phys k x ↔ ¬Function.Surjective x := by
  classical
  rw [phys,actualFits_iff _ _ (by unfold sz;omega) _ (by intro i _; exact (x _).isLt)]
  constructor
  · rintro ⟨t,ht⟩ sur
    obtain ⟨a,ha⟩ := sur t
    have h := ht a.val a.isLt
    simp [Fin.ofNat, Nat.mod_eq_of_lt a.isLt] at h
    exact h (by simpa [ha])
  · intro no
    unfold Function.Surjective at no
    push_neg at no
    obtain ⟨t,ht⟩ := no
    exact ⟨t, fun i _ eq => ht (Fin.ofNat (sz k) i) (Fin.ext eq.symm)⟩
end PEqualNP.Outside.L_lib_2991

namespace PEqualNP.Outside.L_lib_2991.Wd

variable {p : Nat}

def pre (d : Nat) (y : Fin p → Fin p) : Finset (Fin p) :=
  (Finset.univ.filter (fun i : Fin p => i.val < d)).image y

def tr (d : Nat) (y : Fin p → Fin p) : Fin p → Fin p := fun i => if i.val < d then y i else i

theorem mem_pre {d : Nat} {y : Fin p → Fin p} {a : Fin p} :
    a ∈ pre d y ↔ ∃ i : Fin p, i.val < d ∧ y i = a := by
  simp [pre]

theorem pre_congr {d : Nat} {y z : Fin p → Fin p} (h : ∀ i : Fin p, i.val < d → y i = z i) :
    pre d y = pre d z := by
  ext a
  simp only [mem_pre]
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact ⟨i, hi, (h i hi).symm⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨i, hi, h i hi⟩

theorem tr_agree {d : Nat} (y : Fin p → Fin p) : ∀ i : Fin p, i.val < d → tr d y i = y i := by
  intro i hi
  simp [tr, hi]

theorem tr_eq_iff {d : Nat} {y z : Fin p → Fin p} :
    tr d y = tr d z ↔ ∀ i : Fin p, i.val < d → y i = z i := by
  constructor
  · intro h i hi
    have := congrFun h i
    rw [tr_agree y i hi, tr_agree z i hi] at this
    exact this
  · intro h
    funext i
    unfold tr
    split_ifs with hi
    · exact h i hi
    · rfl

theorem pre_tr (d : Nat) (y : Fin p → Fin p) : pre d (tr d y) = pre d y :=
  pre_congr (tr_agree y)

theorem pre_eq_of_tr {d : Nat} {y z : Fin p → Fin p} (h : tr d y = tr d z) :
    pre d y = pre d z := by
  rw [← pre_tr d y, h, pre_tr]

theorem pre_succ {d : Nat} (hd : d < p) (y : Fin p → Fin p) :
    pre (d+1) y = insert (y ⟨d, hd⟩) (pre d y) := by
  ext a
  simp only [mem_pre, Finset.mem_insert]
  constructor
  · rintro ⟨i, hi, rfl⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | h
    · exact Or.inr ⟨i, h, rfl⟩
    · left
      congr 1
      exact Fin.ext h
  · rintro (rfl | ⟨i, hi, rfl⟩)
    · exact ⟨⟨d, hd⟩, by simp, rfl⟩
    · exact ⟨i, by omega, rfl⟩

theorem notMem_pre {d : Nat} (hd : d < p) {y : Fin p → Fin p} (hy : Function.Injective y) :
    y ⟨d, hd⟩ ∉ pre d y := by
  rw [mem_pre]
  rintro ⟨i, hi, he⟩
  have := hy he
  subst this
  simp at hi

theorem pre_zero (y : Fin p → Fin p) : pre 0 y = ∅ := by
  ext a
  simp [mem_pre]

theorem card_pre {y : Fin p → Fin p} (hy : Function.Injective y) :
    ∀ d, d ≤ p → (pre d y).card = d := by
  intro d
  induction d with
  | zero => intro _; simp [pre_zero]
  | succ d ih =>
    intro hd
    rw [pre_succ (by omega), Finset.card_insert_of_notMem (notMem_pre _ hy), ih (by omega)]

theorem pre_full {y : Fin p → Fin p} (hy : Function.Surjective y) {d : Nat} (hd : p ≤ d) :
    pre d y = Finset.univ := by
  ext a
  simp only [mem_pre, Finset.mem_univ, iff_true]
  obtain ⟨i, rfl⟩ := hy a
  exact ⟨i, by omega, rfl⟩

theorem pre_mono {y : Fin p → Fin p} {d e : Nat} (h : d ≤ e) : pre d y ⊆ pre e y := by
  intro a
  simp only [mem_pre]
  rintro ⟨i, hi, rfl⟩
  exact ⟨i, by omega, rfl⟩

theorem inj_of_surj {y : Fin p → Fin p} (hy : Function.Surjective y) : Function.Injective y :=
  Finite.injective_iff_surjective.2 hy

theorem surj_of_inj {y : Fin p → Fin p} (hy : Function.Injective y) : Function.Surjective y :=
  Finite.injective_iff_surjective.1 hy

theorem tr_full (y : Fin p → Fin p) : tr p y = y := by
  funext i
  exact tr_agree y i i.isLt

theorem tr_zero (y z : Fin p → Fin p) : tr 0 y = tr 0 z :=
  tr_eq_iff.2 (fun i hi => absurd hi (Nat.not_lt_zero _))

section count

variable (B : Finset (Fin p → Fin p))

def N (d : Nat) (S : Finset (Fin p)) : Nat :=
  ((B.filter (fun y => pre d y = S)).image (tr d)).card

def C (d : Nat) (T : Finset (Fin p)) : Nat :=
  ((B.filter (fun y => pre d y ⊆ T)).image (tr d)).card

def Pre (d : Nat) : Finset (Fin p → Fin p) := B.image (tr d)

variable {B}

theorem tr_tr {d : Nat} (y : Fin p → Fin p) : tr d (tr (d+1) y) = tr d y :=
  tr_eq_iff.2 (fun i hi => tr_agree y i (by omega))

theorem F1 (hinj : ∀ y ∈ B, Function.Injective y) {d : Nat} (hd : d < p) (T : Finset (Fin p)) :
    N B (d+1) T ≤ C B d T := by
  unfold N C
  apply Finset.card_le_card_of_injOn (tr d)
  · intro v hv
    simp only [Finset.coe_image, Finset.coe_filter, Set.mem_image, Set.mem_setOf_eq] at hv ⊢
    obtain ⟨y, ⟨hyB, hyT⟩, rfl⟩ := hv
    refine ⟨y, ⟨hyB, ?_⟩, (tr_tr y).symm⟩
    rw [← hyT]
    exact pre_mono (by omega)
  · intro v1 hv1 v2 hv2 he
    simp only [Finset.coe_image, Finset.coe_filter, Set.mem_image, Set.mem_setOf_eq] at hv1 hv2
    obtain ⟨y1, ⟨hy1B, hy1T⟩, rfl⟩ := hv1
    obtain ⟨y2, ⟨hy2B, hy2T⟩, rfl⟩ := hv2
    rw [tr_tr, tr_tr] at he
    have ag := tr_eq_iff.1 he
    have hp : pre d y1 = pre d y2 := pre_congr ag
    have hlast : y1 ⟨d, hd⟩ = y2 ⟨d, hd⟩ := by
      have m1 : y1 ⟨d, hd⟩ ∈ pre (d+1) y2 := by
        rw [hy2T, ← hy1T, pre_succ hd]
        exact Finset.mem_insert_self _ _
      rw [pre_succ hd, Finset.mem_insert] at m1
      rcases m1 with m1 | m1
      · exact m1
      · rw [← hp] at m1
        exact absurd m1 (notMem_pre hd (hinj y1 hy1B))
    apply tr_eq_iff.2
    intro i hi
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | h
    · exact ag i h
    · have : i = ⟨d, hd⟩ := Fin.ext h
      rw [this]
      exact hlast

theorem C_le (d : Nat) (T : Finset (Fin p)) : C B d T ≤ (Pre B d).card :=
  Finset.card_le_card (Finset.image_subset_image (Finset.filter_subset _ _))

theorem N_le (d : Nat) (S : Finset (Fin p)) : N B d S ≤ (Pre B d).card :=
  Finset.card_le_card (Finset.image_subset_image (Finset.filter_subset _ _))

theorem inter_small {T1 T2 : Finset (Fin p)} {d : Nat} (hT : T1 ≠ T2) (c1 : T1.card = d+1)
    (c2 : T2.card = d+1) : (T1 ∩ T2).card ≤ d := by
  by_contra hc
  have h1 : T1 ∩ T2 = T1 :=
    Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
  have h2 : T1 ⊆ T2 := by
    rw [← h1]
    exact Finset.inter_subset_right
  exact hT (Finset.eq_of_subset_of_card_le h2 (by omega))

theorem F3 (hinj : ∀ y ∈ B, Function.Injective y) {d : Nat} (hd : d ≤ p)
    {T1 T2 : Finset (Fin p)} (hT : T1 ≠ T2) (c1 : T1.card = d+1) (c2 : T2.card = d+1) :
    C B d T1 + C B d T2 ≤ (Pre B d).card + N B d (T1 ∩ T2) := by
  unfold C N
  rw [← Finset.card_union_add_card_inter]
  apply Nat.add_le_add
  · apply Finset.card_le_card
    intro v hv
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter] at hv
    unfold Pre
    rw [Finset.mem_image]
    rcases hv with ⟨y, ⟨hy, _⟩, rfl⟩ | ⟨y, ⟨hy, _⟩, rfl⟩
    · exact ⟨y, hy, rfl⟩
    · exact ⟨y, hy, rfl⟩
  · apply Finset.card_le_card
    intro v hv
    simp only [Finset.mem_inter, Finset.mem_image, Finset.mem_filter] at hv ⊢
    obtain ⟨⟨y1, ⟨hy1, s1⟩, rfl⟩, ⟨y2, ⟨hy2, s2⟩, e2⟩⟩ := hv
    refine ⟨y1, ⟨hy1, ?_⟩, rfl⟩
    have hp : pre d y2 = pre d y1 := pre_eq_of_tr e2
    rw [hp] at s2
    have sub : pre d y1 ⊆ T1 ∩ T2 := Finset.subset_inter s1 s2
    have cy : (pre d y1).card = d := card_pre (hinj y1 hy1) d hd
    exact Finset.eq_of_subset_of_card_le sub (by rw [cy]; exact inter_small hT c1 c2)

theorem F4 {d : Nat} {T1 T2 : Finset (Fin p)}
    (h : ∀ y ∈ B, pre d y = T1 ∨ pre d y = T2) :
    (Pre B d).card ≤ N B d T1 + N B d T2 := by
  unfold Pre N
  refine le_trans (Finset.card_le_card ?_) (Finset.card_union_le _ _)
  intro v hv
  rw [Finset.mem_image] at hv
  obtain ⟨y, hy, rfl⟩ := hv
  rw [Finset.mem_union, Finset.mem_image, Finset.mem_image]
  rcases h y hy with e | e
  · exact Or.inl ⟨y, Finset.mem_filter.2 ⟨hy, e⟩, rfl⟩
  · exact Or.inr ⟨y, Finset.mem_filter.2 ⟨hy, e⟩, rfl⟩

theorem F4' {d : Nat} {T : Finset (Fin p)} (h : ∀ y ∈ B, pre d y = T) :
    (Pre B d).card ≤ N B d T := by
  unfold Pre N
  apply Finset.card_le_card
  intro v hv
  rw [Finset.mem_image] at hv
  obtain ⟨y, hy, rfl⟩ := hv
  exact Finset.mem_image.2 ⟨y, Finset.mem_filter.2 ⟨hy, h y hy⟩, rfl⟩

def P2 (B : Finset (Fin p → Fin p)) : Prop :=
  ∀ d, ∀ y1 ∈ B, ∀ y2 ∈ B, ∀ y3 ∈ B,
    pre d y1 = pre d y2 ∨ pre d y1 = pre d y3 ∨ pre d y2 = pre d y3

theorem two_sets (hP : P2 B) (e : Nat) (hne : B.Nonempty) :
    ∃ y1 ∈ B, ∃ y2 ∈ B, ∀ y ∈ B, pre e y = pre e y1 ∨ pre e y = pre e y2 := by
  obtain ⟨y1, h1⟩ := hne
  by_cases h : ∃ y2 ∈ B, pre e y2 ≠ pre e y1
  · obtain ⟨y2, h2, ne⟩ := h
    refine ⟨y1, h1, y2, h2, fun y hy => ?_⟩
    rcases hP e y1 h1 y2 h2 y hy with c | c | c
    · exact absurd c.symm ne
    · exact Or.inl c.symm
    · exact Or.inr c.symm
  · push_neg at h
    exact ⟨y1, h1, y1, h1, fun y hy => Or.inl (h y hy)⟩

theorem Pre_zero_card : (Pre B 0).card ≤ 1 := by
  unfold Pre
  apply Finset.card_le_one.2
  intro a ha b hb
  rw [Finset.mem_image] at ha hb
  obtain ⟨y, _, rfl⟩ := ha
  obtain ⟨z, _, rfl⟩ := hb
  exact tr_zero y z

theorem inv (hinj : ∀ y ∈ B, Function.Injective y) (hP : P2 B) :
    ∀ d, d ≤ p → (Pre B d).card ≤ Nat.fib (d+2) ∧ ∀ S, N B d S ≤ Nat.fib (d+1) := by
  intro d
  induction d with
  | zero =>
    intro _
    have e1 : Nat.fib (0+2) = 1 := rfl
    have e2 : Nat.fib (0+1) = 1 := rfl
    rw [e1, e2]
    refine ⟨Pre_zero_card (B := B), fun S => ?_⟩
    have := N_le (B := B) 0 S
    have := Pre_zero_card (B := B)
    omega
  | succ d ih =>
    intro hd
    obtain ⟨ih1, ih2⟩ := ih (by omega)
    have hN : ∀ S, N B (d+1) S ≤ Nat.fib (d+2) := by
      intro S
      have := F1 hinj (by omega : d < p) S
      have := C_le (B := B) d S
      omega
    refine ⟨?_, hN⟩
    show (Pre B (d+1)).card ≤ Nat.fib (d+3)
    have f3 : Nat.fib (d+3) = Nat.fib (d+1) + Nat.fib (d+2) := Nat.fib_add_two
    rcases B.eq_empty_or_nonempty with he | hne
    · subst he
      rw [Pre, Finset.image_empty, Finset.card_empty]
      exact Nat.zero_le _
    obtain ⟨y1, h1, y2, h2, hy⟩ := two_sets hP (d+1) hne
    by_cases e : pre (d+1) y1 = pre (d+1) y2
    · have a1 := F4' (B := B) (d := d+1) (T := pre (d+1) y1)
        (fun y hy' => by rcases hy y hy' with c | c <;> [exact c; exact c.trans e.symm])
      have a2 := hN (pre (d+1) y1)
      omega
    · have a1 := F4 hy
      have a2 := F1 hinj (by omega : d < p) (pre (d+1) y1)
      have a3 := F1 hinj (by omega : d < p) (pre (d+1) y2)
      have a4 := F3 hinj (by omega : d ≤ p) e (card_pre (hinj y1 h1) (d+1) hd)
        (card_pre (hinj y2 h2) (d+1) hd)
      have a5 := ih2 (pre (d+1) y1 ∩ pre (d+1) y2)
      omega

theorem B_eq_N (hsurj : ∀ y ∈ B, Function.Surjective y) : B.card = N B p Finset.univ := by
  unfold N
  have : B.filter (fun y => pre p y = Finset.univ) = B := by
    apply Finset.filter_true_of_mem
    intro y hy
    exact pre_full (hsurj y hy) le_rfl
  rw [this]
  have e : B.image (tr p) = B := by
    ext v
    simp [tr_full]
  rw [e]

theorem bound (hsurj : ∀ y ∈ B, Function.Surjective y) (hP : P2 B) :
    B.card ≤ Nat.fib (p+1) := by
  rw [B_eq_N hsurj]
  exact (inv (fun y hy => inj_of_surj (hsurj y hy)) hP p le_rfl).2 _

end count

end PEqualNP.Outside.L_lib_2991.Wd

namespace PEqualNP.Outside.L_lib_2991.Wd

variable {p : Nat} [NeZero p]

def run (start : Fin 3) (stepAt : Nat → Fin 3 → Fin p → Fin 3) (y : Fin p → Fin p)
    (d : Nat) : Fin 3 :=
  (List.range d).foldl (fun state i => stepAt i state (y (Fin.ofNat p i))) start

theorem run_zero (start : Fin 3) (stepAt : Nat → Fin 3 → Fin p → Fin 3) (y : Fin p → Fin p) :
    run start stepAt y 0 = start := rfl

theorem run_succ (start : Fin 3) (stepAt : Nat → Fin 3 → Fin p → Fin 3) (y : Fin p → Fin p)
    (d : Nat) : run start stepAt y (d+1) = stepAt d (run start stepAt y d) (y (Fin.ofNat p d)) := by
  simp [run, List.range_succ, List.foldl_append]

theorem ofNat_eq {i : Nat} (hi : i < p) : (Fin.ofNat p i : Fin p) = ⟨i, hi⟩ :=
  Fin.ext (by simp [Nat.mod_eq_of_lt hi])

theorem run_congr (start : Fin 3) (stepAt : Nat → Fin 3 → Fin p → Fin 3) {y z : Fin p → Fin p} :
    ∀ d, d ≤ p → (∀ i : Fin p, i.val < d → y i = z i) →
      run start stepAt y d = run start stepAt z d := by
  intro d
  induction d with
  | zero => intro _ _; rfl
  | succ d ih =>
    intro hd h
    rw [run_succ, run_succ, ih (by omega) (fun i hi => h i (by omega)), ofNat_eq (by omega),
      h ⟨d, by omega⟩ (by simp)]

theorem run_splice (start : Fin 3) (stepAt : Nat → Fin 3 → Fin p → Fin 3) {y z w : Fin p → Fin p}
    {d : Nat} (hd : d ≤ p) (e : run start stepAt y d = run start stepAt z d)
    (hw1 : ∀ i : Fin p, i.val < d → w i = y i) (hw2 : ∀ i : Fin p, d ≤ i.val → w i = z i) :
    run start stepAt w p = run start stepAt z p := by
  have key : ∀ j, d + j ≤ p → run start stepAt w (d+j) = run start stepAt z (d+j) := by
    intro j
    induction j with
    | zero => intro _; exact (run_congr start stepAt d hd hw1).trans e
    | succ j ih =>
      intro hj
      rw [← Nat.add_assoc, run_succ, run_succ, ih (by omega), ofNat_eq (by omega),
        hw2 ⟨d+j, by omega⟩ (by simp)]
  have := key (p - d) (by omega)
  rwa [Nat.add_sub_cancel' hd] at this

def splice (d : Nat) (u y : Fin p → Fin p) : Fin p → Fin p := fun i => if i.val < d then u i else y i

theorem splice_miss {d : Nat} {u y : Fin p → Fin p} (hy : Function.Injective y) {a : Fin p}
    (ha : a ∈ pre d y) (hu : a ∉ pre d u) : ¬ Function.Surjective (splice d u y) := by
  intro hs
  obtain ⟨i, hi⟩ := hs a
  unfold splice at hi
  split_ifs at hi with h
  · exact hu (mem_pre.2 ⟨i, h, hi⟩)
  · obtain ⟨j, hj, hja⟩ := mem_pre.1 ha
    have := hy (hi.trans hja.symm)
    subst this
    exact h hj

def Rd (B : Finset (Fin p → Fin p)) : Prop :=
  ∃ (start : Fin 3) (stepAt : Nat → Fin 3 → Fin p → Fin 3) (reject : Fin 3 → Prop),
    ∀ x, x ∈ B ↔ reject (run start stepAt x p)

theorem cross {B : Finset (Fin p → Fin p)} {start : Fin 3} {stepAt : Nat → Fin 3 → Fin p → Fin 3}
    {reject : Fin 3 → Prop} (hB : ∀ x, x ∈ B ↔ reject (run start stepAt x p))
    (hs : ∀ y ∈ B, Function.Surjective y) {d : Nat} (hd : d ≤ p) {u y : Fin p → Fin p}
    (hyB : y ∈ B) (e : run start stepAt u d = run start stepAt y d) (ne : pre d u ≠ pre d y)
    (cu : (pre d u).card ≤ d) : False := by
  have hinj := inj_of_surj (hs y hyB)
  have cy := card_pre hinj d hd
  have nsub : ¬ pre d y ⊆ pre d u := fun h =>
    ne (Finset.eq_of_subset_of_card_le h (by omega)).symm
  obtain ⟨a, ha, hau⟩ := Finset.not_subset.1 nsub
  have hw : splice d u y ∈ B := by
    rw [hB, run_splice start stepAt hd e (fun i hi => by simp [splice, hi])
      (fun i hi => by simp [splice, show ¬ i.val < d by omega])]
    exact (hB y).1 hyB
  exact splice_miss hinj ha hau (hs _ hw)

theorem pre_const {d : Nat} (hd1 : 1 ≤ d) (e : Fin p) : pre d (fun _ => e) = {e} := by
  ext a
  rw [mem_pre, Finset.mem_singleton]
  constructor
  · rintro ⟨_, _, h⟩
    exact h.symm
  · intro h
    exact ⟨⟨0, Nat.pos_of_ne_zero (NeZero.ne p)⟩, by simp; omega, h.symm⟩

theorem pre_one (y : Fin p → Fin p) : pre 1 y = {y ⟨0, Nat.pos_of_ne_zero (NeZero.ne p)⟩} := by
  rw [pre_succ (Nat.pos_of_ne_zero (NeZero.ne p)), pre_zero]
  rfl

theorem P2_of_Rd (hp : p = 2 ∨ 4 ≤ p) {B : Finset (Fin p → Fin p)} (hR : Rd B)
    (hs : ∀ y ∈ B, Function.Surjective y) : P2 B := by
  intro d y1 h1 y2 h2 y3 h3
  by_contra hc
  push_neg at hc
  obtain ⟨n12, n13, n23⟩ := hc
  obtain ⟨st, f, rej, hB⟩ := hR
  have hp0 : 0 < p := Nat.pos_of_ne_zero (NeZero.ne p)
  by_cases hdp : p ≤ d
  · exact n12 ((pre_full (hs y1 h1) hdp).trans (pre_full (hs y2 h2) hdp).symm)
  push_neg at hdp
  by_cases hd0 : d = 0
  · subst hd0
    exact n12 ((pre_zero y1).trans (pre_zero y2).symm)
  have c1 := card_pre (inj_of_surj (hs y1 h1)) d hdp.le
  have c2 := card_pre (inj_of_surj (hs y2 h2)) d hdp.le
  have c3 := card_pre (inj_of_surj (hs y3 h3)) d hdp.le
  have r12 : run st f y1 d ≠ run st f y2 d := fun e =>
    cross hB hs hdp.le h2 e n12 (by omega)
  have r13 : run st f y1 d ≠ run st f y3 d := fun e =>
    cross hB hs hdp.le h3 e n13 (by omega)
  have r23 : run st f y2 d ≠ run st f y3 d := fun e =>
    cross hB hs hdp.le h3 e n23 (by omega)

  obtain ⟨e, he⟩ : ∃ e : Fin p, (d = 1 → e ∉ pre d y1 ∧ e ∉ pre d y2 ∧ e ∉ pre d y3) := by
    by_cases hd1 : d = 1
    · subst hd1
      rw [pre_one, pre_one, pre_one] at *
      rcases hp with hp | hp
      · exfalso
        have v1 := (y1 ⟨0, hp0⟩).isLt
        have v2 := (y2 ⟨0, hp0⟩).isLt
        have v3 := (y3 ⟨0, hp0⟩).isLt
        have q12 : (y1 ⟨0, hp0⟩).val ≠ (y2 ⟨0, hp0⟩).val := fun h => n12 (by rw [Fin.ext h])
        have q13 : (y1 ⟨0, hp0⟩).val ≠ (y3 ⟨0, hp0⟩).val := fun h => n13 (by rw [Fin.ext h])
        have q23 : (y2 ⟨0, hp0⟩).val ≠ (y3 ⟨0, hp0⟩).val := fun h => n23 (by rw [Fin.ext h])
        omega
      · by_contra hno
        push_neg at hno
        have sub : (Finset.univ : Finset (Fin p)) ⊆
            {y1 ⟨0, hp0⟩, y2 ⟨0, hp0⟩, y3 ⟨0, hp0⟩} := by
          intro e _
          obtain ⟨_, h⟩ := hno e
          simp only [Finset.mem_singleton] at h
          simp only [Finset.mem_insert, Finset.mem_singleton]
          by_cases g1 : e = y1 ⟨0, hp0⟩
          · exact Or.inl g1
          by_cases g2 : e = y2 ⟨0, hp0⟩
          · exact Or.inr (Or.inl g2)
          exact Or.inr (Or.inr (h g1 g2))
        have := Finset.card_le_card sub
        rw [Finset.card_univ, Fintype.card_fin] at this
        have := Finset.card_le_three (a := y1 ⟨0, hp0⟩) (b := y2 ⟨0, hp0⟩) (c := y3 ⟨0, hp0⟩)
        omega
    · exact ⟨⟨0, hp0⟩, fun h => absurd h hd1⟩
  have hu := pre_const (show 1 ≤ d by omega) e
  have cu : (pre d (fun _ => e)).card ≤ d := by rw [hu, Finset.card_singleton]; omega
  have nu : ∀ y : Fin p → Fin p, (pre d y).card = d → (d = 1 → e ∉ pre d y) →
      pre d (fun _ => e) ≠ pre d y := by
    intro y cy hy he'
    rw [hu] at he'
    by_cases hd1 : d = 1
    · exact hy hd1 (by rw [← he']; exact Finset.mem_singleton_self e)
    · rw [← he', Finset.card_singleton] at cy
      exact hd1 cy.symm
  have ru := (run st f (fun _ => e) d).isLt
  have v1 := (run st f y1 d).isLt
  have v2 := (run st f y2 d).isLt
  have v3 := (run st f y3 d).isLt
  have w12 : (run st f y1 d).val ≠ (run st f y2 d).val := fun h => r12 (Fin.ext h)
  have w13 : (run st f y1 d).val ≠ (run st f y3 d).val := fun h => r13 (Fin.ext h)
  have w23 : (run st f y2 d).val ≠ (run st f y3 d).val := fun h => r23 (Fin.ext h)
  rcases (by omega : (run st f (fun _ => e) d).val = (run st f y1 d).val ∨
      (run st f (fun _ => e) d).val = (run st f y2 d).val ∨
      (run st f (fun _ => e) d).val = (run st f y3 d).val) with g | g | g
  · exact cross hB hs hdp.le h1 (Fin.ext g) (nu y1 c1 (fun h => (he h).1)) cu
  · exact cross hB hs hdp.le h2 (Fin.ext g) (nu y2 c2 (fun h => (he h).2.1)) cu
  · exact cross hB hs hdp.le h3 (Fin.ext g) (nu y3 c3 (fun h => (he h).2.2)) cu

end PEqualNP.Outside.L_lib_2991.Wd

namespace PEqualNP.Outside.L_lib_2991.Wd

variable {p : Nat} {B : Finset (Fin p → Fin p)}

theorem down (hinj : ∀ y ∈ B, Function.Injective y) (hP : P2 B) {d : Nat} (hd : d + 1 < p)
    (h : (Pre B (d+1)).card = Nat.fib (d+3)) :
    (Pre B d).card = Nat.fib (d+2) ∧ ∃ y1 ∈ B, ∃ y2 ∈ B, pre (d+1) y1 ≠ pre (d+1) y2 ∧
      (∀ y ∈ B, pre (d+1) y = pre (d+1) y1 ∨ pre (d+1) y = pre (d+1) y2) ∧
      N B d (pre (d+1) y1 ∩ pre (d+1) y2) = Nat.fib (d+1) ∧
      N B (d+1) (pre (d+1) y1) = C B d (pre (d+1) y1) ∧
      N B (d+1) (pre (d+1) y2) = C B d (pre (d+1) y2) ∧
      (Pre B (d+1)).card = N B (d+1) (pre (d+1) y1) + N B (d+1) (pre (d+1) y2) := by
  obtain ⟨i1, i2⟩ := inv hinj hP d (by omega)
  have f3 : Nat.fib (d+3) = Nat.fib (d+1) + Nat.fib (d+2) := Nat.fib_add_two
  have fp : 0 < Nat.fib (d+1) := Nat.fib_pos.2 (by omega)
  rcases B.eq_empty_or_nonempty with he | hne
  · subst he
    rw [Pre, Finset.image_empty, Finset.card_empty] at h
    omega
  obtain ⟨y1, h1, y2, h2, hy⟩ := two_sets hP (d+1) hne
  by_cases e : pre (d+1) y1 = pre (d+1) y2
  · exfalso
    have a1 := F4' (B := B) (d := d+1) (T := pre (d+1) y1)
      (fun y hy' => by rcases hy y hy' with c | c <;> [exact c; exact c.trans e.symm])
    have a2 := F1 hinj (by omega : d < p) (pre (d+1) y1)
    have a3 := C_le (B := B) d (pre (d+1) y1)
    omega
  have a1 := F4 hy
  have a2 := F1 hinj (by omega : d < p) (pre (d+1) y1)
  have a3 := F1 hinj (by omega : d < p) (pre (d+1) y2)
  have a4 := F3 hinj (by omega : d ≤ p) e (card_pre (hinj y1 h1) (d+1) (by omega))
    (card_pre (hinj y2 h2) (d+1) (by omega))
  have a5 := i2 (pre (d+1) y1 ∩ pre (d+1) y2)
  refine ⟨by omega, y1, h1, y2, h2, e, hy, by omega, by omega, by omega, by omega⟩

theorem tight_all (hsurj : ∀ y ∈ B, Function.Surjective y) (hP : P2 B)
    (hB : B.card = Nat.fib (p+1)) (hp : 1 ≤ p) :
    ∀ d, d + 1 ≤ p → (Pre B d).card = Nat.fib (d+2) := by
  have hinj : ∀ y ∈ B, Function.Injective y := fun y hy => inj_of_surj (hsurj y hy)
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
  have top : (Pre B q).card = Nat.fib (q+2) := by
    have a1 := B_eq_N hsurj
    have a2 := F1 hinj (by omega : q < q+1) Finset.univ
    have a3 := C_le (B := B) q Finset.univ
    have a4 := (inv hinj hP q (by omega)).1
    have hB' : B.card = Nat.fib (q+2) := hB
    omega
  have key : ∀ j, j ≤ q → (Pre B (q - j)).card = Nat.fib (q - j + 2) := by
    intro j
    induction j with
    | zero => intro _; simpa using top
    | succ j ih =>
      intro hj
      have e1 : q - j = (q - (j+1)) + 1 := by omega
      have h' := ih (by omega)
      rw [e1] at h'
      exact (down hinj hP (d := q - (j+1)) (by omega) h').1
  intro d hd
  have := key (q - d) (by omega)
  rwa [show q - (q - d) = d by omega] at this

def Xs (B : Finset (Fin p → Fin p)) (d : Nat) : Finset (Fin p) :=
  Finset.univ.filter (fun a => ∀ y ∈ B, a ∈ pre (d+1) y)

theorem mem_Xs {d : Nat} {a : Fin p} : a ∈ Xs B d ↔ ∀ y ∈ B, a ∈ pre (d+1) y := by
  simp [Xs]

theorem N_pos {d : Nat} {S : Finset (Fin p)} (h : 0 < N B d S) : ∃ w ∈ B, pre d w = S := by
  unfold N at h
  obtain ⟨v, hv⟩ := Finset.card_pos.1 h
  rw [Finset.mem_image] at hv
  obtain ⟨w, hw, _⟩ := hv
  rw [Finset.mem_filter] at hw
  exact ⟨w, hw.1, hw.2⟩

theorem Xs_spec (hsurj : ∀ y ∈ B, Function.Surjective y) (hP : P2 B)
    (hB : B.card = Nat.fib (p+1)) {d : Nat} (hd : d + 1 < p) :
    (Xs B d).card = d ∧ ∃ w ∈ B, pre d w = Xs B d := by
  have hinj : ∀ y ∈ B, Function.Injective y := fun y hy => inj_of_surj (hsurj y hy)
  have t := tight_all hsurj hP hB (by omega) (d+1) (by omega)
  obtain ⟨_, y1, h1, y2, h2, _, hy, hN, _⟩ := down hinj hP hd t
  have eq : Xs B d = pre (d+1) y1 ∩ pre (d+1) y2 := by
    ext a
    rw [mem_Xs, Finset.mem_inter]
    constructor
    · intro h
      exact ⟨h y1 h1, h y2 h2⟩
    · rintro ⟨g1, g2⟩ y hy'
      rcases hy y hy' with c | c <;> rw [c] <;> assumption
  obtain ⟨w, hw, hwe⟩ := N_pos (B := B) (d := d) (S := pre (d+1) y1 ∩ pre (d+1) y2)
    (by rw [hN]; exact Nat.fib_pos.2 (by omega))
  rw [eq, ← hwe]
  exact ⟨card_pre (hinj w hw) d (by omega), w, hw, rfl⟩

theorem kcore (hinj : ∀ y ∈ B, Function.Injective y) {d : Nat} {y : Fin p → Fin p}
    (hy : y ∈ B) {TA TB : Finset (Fin p)} (hyT : pre (d+1) y = TA ∨ pre (d+1) y = TB)
    (hC : C B d TB ≤ N B d (TA ∩ TB)) : pre d y ⊆ TA := by
  rcases hyT with c | c
  · rw [← c]
    exact pre_mono (by omega)
  · have sub : (B.filter (fun y => pre d y = TA ∩ TB)).image (tr d) ⊆
        (B.filter (fun y => pre d y ⊆ TB)).image (tr d) := by
      apply Finset.image_subset_image
      intro z hz
      rw [Finset.mem_filter] at hz ⊢
      exact ⟨hz.1, by rw [hz.2]; exact Finset.inter_subset_right⟩
    have eq := Finset.eq_of_subset_of_card_le sub hC
    have mem : tr d y ∈ (B.filter (fun y => pre d y ⊆ TB)).image (tr d) :=
      Finset.mem_image.2 ⟨y, Finset.mem_filter.2 ⟨hy, by rw [← c]; exact pre_mono (by omega)⟩, rfl⟩
    rw [← eq, Finset.mem_image] at mem
    obtain ⟨y', hy', he⟩ := mem
    rw [Finset.mem_filter] at hy'
    rw [← pre_eq_of_tr he, hy'.2]
    exact Finset.inter_subset_left

theorem K (hsurj : ∀ y ∈ B, Function.Surjective y) (hP : P2 B)
    (hB : B.card = Nat.fib (p+1)) {d : Nat} (hd : d + 2 < p) {y z : Fin p → Fin p}
    (hy : y ∈ B) (hz : z ∈ B) : pre d y ⊆ pre (d+2) z := by
  have hinj : ∀ y ∈ B, Function.Injective y := fun y hy => inj_of_surj (hsurj y hy)
  have t1 : (Pre B (d+1)).card = Nat.fib (d+3) := tight_all hsurj hP hB (by omega) (d+1) (by omega)
  have t2 : (Pre B (d+2)).card = Nat.fib (d+4) := tight_all hsurj hP hB (by omega) (d+2) (by omega)
  obtain ⟨_, y1, h1, y2, h2, _, hyT, hN, e1, e2, hsum⟩ := down hinj hP (d := d) (by omega) t1
  obtain ⟨_, z1, g1, z2, g2, _, hzU, hM0, _⟩ := down hinj hP (d := d+1) (by omega) t2
  have hM : N B (d+1) (pre (d+2) z1 ∩ pre (d+2) z2) = Nat.fib (d+2) := hM0
  have f3 : Nat.fib (d+3) = Nat.fib (d+1) + Nat.fib (d+2) := Nat.fib_add_two
  obtain ⟨w, hw, hwe⟩ := N_pos (B := B) (d := d+1) (S := pre (d+2) z1 ∩ pre (d+2) z2)
    (by rw [hM]; exact Nat.fib_pos.2 (by omega))
  have hJ : pre (d+2) z1 ∩ pre (d+2) z2 ⊆ pre (d+2) z := by
    rcases hzU z hz with c | c <;> rw [c]
    · exact Finset.inter_subset_left
    · exact Finset.inter_subset_right
  refine le_trans ?_ hJ
  rw [← hwe]
  rcases hyT w hw with c | c
  · rw [c]
    rw [← hwe, c] at hM
    apply kcore hinj hy (hyT y hy)
    omega
  · rw [c]
    rw [← hwe, c] at hM
    rw [Finset.inter_comm] at hN
    apply kcore hinj hy (hyT y hy).symm
    omega

end PEqualNP.Outside.L_lib_2991.Wd

namespace PEqualNP.Outside.L_lib_2991.Wd

variable {p : Nat} {B : Finset (Fin p → Fin p)}

def NearP (x y : Fin p → Fin p) : Prop :=
  ∃ σ : Equiv.Perm (Fin p), (∀ i : Fin p, Nat.dist (σ i).val i.val ≤ 1) ∧ ∀ i : Fin p, y i = x (σ i)

theorem near_of_sand {x y : Fin p → Fin p} (hx : Function.Injective x) (hy : Function.Injective y)
    (hs : ∀ d, pre (d-1) x ⊆ pre d y ∧ pre d y ⊆ pre (d+1) x) : NearP x y := by
  let ex := Equiv.ofBijective x ⟨hx, surj_of_inj hx⟩
  let ey := Equiv.ofBijective y ⟨hy, surj_of_inj hy⟩
  have hxs : ∀ i, x ((ey.trans ex.symm) i) = y i := by
    intro i
    show ex (ex.symm (y i)) = y i
    exact ex.apply_symm_apply _
  refine ⟨ey.trans ex.symm, fun i => ?_, fun i => (hxs i).symm⟩
  have hj := hxs i
  generalize (ey.trans ex.symm) i = j at hj ⊢
  have up : j.val < i.val + 2 := by
    have m : y i ∈ pre (i.val+1) y := mem_pre.2 ⟨i, by omega, rfl⟩
    obtain ⟨j', hj', e⟩ := mem_pre.1 ((hs (i.val+1)).2 m)
    have := hx (e.trans hj.symm)
    subst this
    exact hj'
  have lo : i.val ≤ j.val + 1 := by
    by_contra hc
    have m : x j ∈ pre (i.val - 1) x := mem_pre.2 ⟨j, by omega, rfl⟩
    obtain ⟨i', hi', e⟩ := mem_pre.1 ((hs i.val).1 m)
    have := hy (e.trans hj)
    subst this
    omega
  unfold Nat.dist
  omega

theorem sand_of_near {x y : Fin p → Fin p} (hx : Function.Injective x) (h : NearP x y) :
    Function.Injective y ∧ ∀ d, pre (d-1) x ⊆ pre d y ∧ pre d y ⊆ pre (d+1) x := by
  obtain ⟨σ, hd, hy⟩ := h
  refine ⟨fun i j e => ?_, fun d => ⟨?_, ?_⟩⟩
  · rw [hy, hy] at e
    exact σ.injective (hx e)
  · intro a ha
    obtain ⟨j, hj, rfl⟩ := mem_pre.1 ha
    have h1 := hd (σ.symm j)
    rw [Equiv.apply_symm_apply] at h1
    unfold Nat.dist at h1
    refine mem_pre.2 ⟨σ.symm j, by omega, ?_⟩
    rw [hy, Equiv.apply_symm_apply]
  · intro a ha
    obtain ⟨i, hi, rfl⟩ := mem_pre.1 ha
    have h1 := hd i
    unfold Nat.dist at h1
    exact mem_pre.2 ⟨σ i, by omega, (hy i).symm⟩

theorem top (hsurj : ∀ y ∈ B, Function.Surjective y) (hP : P2 B)
    (hB : B.card = Nat.fib (p+1)) (hp : 2 ≤ p) :
    ∃ Z : Finset (Fin p), Z.card = p - 1 ∧ (∀ y ∈ B, pre (p-2) y ⊆ Z) ∧ Xs B (p-2) ⊆ Z := by
  have hinj : ∀ y ∈ B, Function.Injective y := fun y hy => inj_of_surj (hsurj y hy)
  by_cases h2 : p = 2
  · subst h2
    have := (Xs_spec hsurj hP hB (d := 0) (by omega)).1
    rw [Finset.card_eq_zero] at this
    refine ⟨{⟨0, by omega⟩}, by simp, fun y _ => ?_, ?_⟩
    · show pre 0 y ⊆ _
      rw [pre_zero]
      exact Finset.empty_subset _
    · show Xs B 0 ⊆ _
      rw [this]
      exact Finset.empty_subset _
  · obtain ⟨q, rfl⟩ : ∃ q, p = q + 3 := ⟨p-3, by omega⟩
    have t : (Pre B (q+1)).card = Nat.fib (q+3) :=
      tight_all hsurj hP hB (by omega) (q+1) (by omega)
    obtain ⟨_, y1, h1, y2, h2', _, hy, hN, _⟩ := down hinj hP (d := q) (by omega) t
    obtain ⟨w, hw, hwe⟩ := N_pos (B := B) (d := q) (S := pre (q+1) y1 ∩ pre (q+1) y2)
      (by rw [hN]; exact Nat.fib_pos.2 (by omega))
    have ci : (pre (q+1) y1 ∩ pre (q+1) y2).card = q := by
      rw [← hwe]
      exact card_pre (hinj w hw) q (by omega)
    have c1 := card_pre (hinj y1 h1) (q+1) (by omega)
    have c2 := card_pre (hinj y2 h2') (q+1) (by omega)
    have cu := Finset.card_union_add_card_inter (pre (q+1) y1) (pre (q+1) y2)
    refine ⟨pre (q+1) y1 ∪ pre (q+1) y2, by omega, ?_, ?_⟩
    · intro y hy'
      show pre (q+1) y ⊆ _
      rcases hy y hy' with c | c <;> rw [c]
      · exact Finset.subset_union_left
      · exact Finset.subset_union_right
    · obtain ⟨w', hw', hwe'⟩ := (Xs_spec hsurj hP hB (d := q+1) (by omega)).2
      show Xs B (q+1) ⊆ _
      rw [← hwe']
      rcases hy w' hw' with c | c <;> rw [c]
      · exact Finset.subset_union_left
      · exact Finset.subset_union_right

def Xc (B : Finset (Fin p → Fin p)) (Z : Finset (Fin p)) (d : Nat) : Finset (Fin p) :=
  if d + 1 < p then Xs B d else if d + 1 = p then Z else Finset.univ

theorem chain (hsurj : ∀ y ∈ B, Function.Surjective y) (hP : P2 B)
    (hB : B.card = Nat.fib (p+1)) (hp : 2 ≤ p) {Z : Finset (Fin p)} (hZc : Z.card = p - 1)
    (hZy : ∀ y ∈ B, pre (p-2) y ⊆ Z) (hZx : Xs B (p-2) ⊆ Z) :
    (∀ d, d ≤ p → (Xc B Z d).card = d) ∧ (∀ d, Xc B Z d ⊆ Xc B Z (d+1)) ∧
    (∀ y ∈ B, ∀ d, Xc B Z (d-1) ⊆ pre d y ∧ pre d y ⊆ Xc B Z (d+1)) := by
  refine ⟨fun d hd => ?_, fun d => ?_, fun y hy d => ⟨?_, ?_⟩⟩
  · unfold Xc
    split_ifs with h1 h2
    · exact (Xs_spec hsurj hP hB h1).1
    · omega
    · rw [Finset.card_univ, Fintype.card_fin]
      omega
  · unfold Xc
    split_ifs <;> first
      | omega
      | exact Finset.subset_univ _
      | (rw [show d = p - 2 by omega]; exact hZx)
      | (intro a ha; rw [mem_Xs] at ha ⊢; intro y hy; exact pre_mono (by omega) (ha y hy))
  · unfold Xc
    split_ifs with h1 h2
    · by_cases d0 : d = 0
      · subst d0
        have := (Xs_spec hsurj hP hB (d := 0) (by omega)).1
        rw [Finset.card_eq_zero] at this
        rw [show (0:Nat) - 1 = 0 from rfl, this]
        exact Finset.empty_subset _
      · intro a ha
        rw [mem_Xs] at ha
        have := ha y hy
        rwa [show d - 1 + 1 = d by omega] at this
    · rw [pre_full (hsurj y hy) (by omega)]
      exact Finset.subset_univ _
    · rw [pre_full (hsurj y hy) (by omega)]
  · unfold Xc
    split_ifs with h1 h2
    · intro a ha
      rw [mem_Xs]
      intro z hz
      exact K hsurj hP hB (by omega) hy hz ha
    · rw [show d = p - 2 by omega]
      exact hZy y hy
    · exact Finset.subset_univ _

theorem make_x (X : Nat → Finset (Fin p)) (hc : ∀ d, d ≤ p → (X d).card = d)
    (hm : ∀ d, X d ⊆ X (d+1)) :
    ∃ x : Fin p → Fin p, Function.Injective x ∧ ∀ d, d ≤ p → pre d x = X d := by
  have one : ∀ i : Fin p, (X (i.val+1) \ X i.val).card = 1 := by
    intro i
    rw [Finset.card_sdiff_of_subset (hm _), hc _ (by omega), hc _ (by omega)]
    omega
  choose x hx using fun i : Fin p => Finset.card_eq_one.1 (one i)
  have mem1 : ∀ i : Fin p, x i ∈ X (i.val+1) := by
    intro i
    have : x i ∈ X (i.val+1) \ X i.val := by rw [hx i]; exact Finset.mem_singleton_self _
    exact (Finset.mem_sdiff.1 this).1
  have mem2 : ∀ i : Fin p, x i ∉ X i.val := by
    intro i
    have : x i ∈ X (i.val+1) \ X i.val := by rw [hx i]; exact Finset.mem_singleton_self _
    exact (Finset.mem_sdiff.1 this).2
  have mono : Monotone X := monotone_nat_of_le_succ hm
  refine ⟨x, fun i j e => ?_, ?_⟩
  · by_contra ne
    rcases lt_or_gt_of_ne (Fin.val_injective.ne ne) with h | h
    · exact mem2 j (e ▸ mono (show i.val + 1 ≤ j.val by omega) (mem1 i))
    · exact mem2 i (e ▸ mono (show j.val + 1 ≤ i.val by omega) (mem1 j))
  · intro d
    induction d with
    | zero =>
      intro _
      rw [pre_zero]
      exact (Finset.card_eq_zero.1 (hc 0 (by omega))).symm
    | succ d ih =>
      intro hd
      rw [pre_succ (by omega), ih (by omega)]
      ext a
      rw [Finset.mem_insert]
      constructor
      · rintro (rfl | h)
        · exact mem1 ⟨d, by omega⟩
        · exact hm d h
      · intro h
        by_cases h' : a ∈ X d
        · exact Or.inr h'
        · left
          have : a ∈ X ((⟨d, by omega⟩ : Fin p).val + 1) \ X (⟨d, by omega⟩ : Fin p).val :=
            Finset.mem_sdiff.2 ⟨h, h'⟩
          rw [hx] at this
          exact Finset.mem_singleton.1 this

theorem base (hsurj : ∀ y ∈ B, Function.Surjective y) (hP : P2 B)
    (hB : B.card = Nat.fib (p+1)) (hp : 2 ≤ p) :
    ∃ x : Fin p → Fin p, Function.Surjective x ∧ ∀ y ∈ B, NearP x y := by
  obtain ⟨Z, hZc, hZy, hZx⟩ := top hsurj hP hB hp
  obtain ⟨hc, hm, hs⟩ := chain hsurj hP hB hp hZc hZy hZx
  obtain ⟨x, hx, hpx⟩ := make_x (Xc B Z) hc hm
  have hall : ∀ d, pre d x = Xc B Z d := by
    intro d
    by_cases hd : d ≤ p
    · exact hpx d hd
    · rw [pre_full (surj_of_inj hx) (by omega)]
      unfold Xc
      rw [if_neg (by omega), if_neg (by omega)]
  refine ⟨x, surj_of_inj hx, fun y hy => near_of_sand hx (inj_of_surj (hsurj y hy)) fun d => ?_⟩
  rw [hall, hall]
  exact hs y hy d

end PEqualNP.Outside.L_lib_2991.Wd

namespace PEqualNP.Outside.L_lib_2991.Wd

variable {p : Nat} [NeZero p]

def nstep (x : Fin p → Fin p) (i : Nat) (s : Fin 3) (c : Fin p) : Fin 3 :=
  if s = 0 then (if c = x (Fin.ofNat p i) then 0
    else if i + 1 < p ∧ c = x (Fin.ofNat p (i+1)) then 1 else 2)
  else if s = 1 then (if c = x (Fin.ofNat p (i-1)) then 0 else 2) else 2

theorem fin3 (s : Fin 3) : s = 0 ∨ s = 1 ∨ s = 2 := by
  fin_cases s <;> simp

theorem pre_two (x : Fin p → Fin p) {d : Nat} (h1 : 1 ≤ d) (hd : d < p) :
    pre (d+1) x = insert (x ⟨d-1, by omega⟩) (insert (x ⟨d, hd⟩) (pre (d-1) x)) := by
  rw [pre_succ hd, Finset.insert_comm]
  congr 1
  have := pre_succ (y := x) (d := d-1) (by omega)
  rw [show d - 1 + 1 = d by omega] at this
  rw [this]

def Sand (x y : Fin p → Fin p) (j : Nat) : Prop :=
  pre (j-1) x ⊆ pre j y ∧ pre j y ⊆ pre (j+1) x

theorem nrun_inv {x : Fin p → Fin p} (hx : Function.Injective x) (y : Fin p → Fin p) :
    ∀ d, d ≤ p →
      (run 0 (nstep x) y d = 0 → pre d y = pre d x ∧ ∀ j ≤ d, Sand x y j) ∧
      (run 0 (nstep x) y d = 1 → ∃ hd : d < p, 1 ≤ d ∧
        pre d y = insert (x ⟨d, hd⟩) (pre (d-1) x) ∧ ∀ j ≤ d, Sand x y j) := by
  intro d
  induction d with
  | zero =>
    intro _
    refine ⟨fun _ => ⟨by rw [pre_zero, pre_zero], fun j hj => ?_⟩, fun h => ?_⟩
    · have : j = 0 := by omega
      subst this
      exact ⟨by rw [pre_zero]; exact Finset.empty_subset _,
        by rw [pre_zero]; exact Finset.empty_subset _⟩
    · rw [run_zero] at h
      exact absurd h (by decide)
  | succ d ih =>
    intro hd
    obtain ⟨ih0, ih1⟩ := ih (by omega)
    have hps := pre_succ hd y
    rw [run_succ, ofNat_eq hd]
    rcases fin3 (run 0 (nstep x) y d) with h | h | h <;> rw [h]
    · obtain ⟨e0, s0⟩ := ih0 h
      unfold nstep
      rw [if_pos rfl]
      by_cases c1 : y ⟨d, hd⟩ = x (Fin.ofNat p d)
      · rw [if_pos c1]
        rw [ofNat_eq hd] at c1
        have eq : pre (d+1) y = pre (d+1) x := by rw [hps, c1, e0, pre_succ hd]
        refine ⟨fun _ => ⟨eq, fun j hj => ?_⟩, fun h' => absurd h' (by decide)⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 (Nat.lt_succ_of_le hj) with hj' | hj'
        · exact s0 j (by omega)
        · subst hj'
          refine ⟨?_, ?_⟩ <;> rw [eq]
          · exact pre_mono (by omega)
          · exact pre_mono (by omega)
      · rw [if_neg c1]
        by_cases c2 : d + 1 < p ∧ y ⟨d, hd⟩ = x (Fin.ofNat p (d+1))
        · rw [if_pos c2]
          obtain ⟨c2a, c2b⟩ := c2
          rw [ofNat_eq c2a] at c2b
          have eq : pre (d+1) y = insert (x ⟨d+1, c2a⟩) (pre (d+1-1) x) := by
            rw [hps, c2b, e0]
            rfl
          refine ⟨fun h' => absurd h' (by decide), fun _ => ⟨c2a, by omega, eq, fun j hj => ?_⟩⟩
          rcases Nat.lt_succ_iff_lt_or_eq.1 (Nat.lt_succ_of_le hj) with hj' | hj'
          · exact s0 j (by omega)
          · subst hj'
            refine ⟨?_, ?_⟩ <;> rw [eq]
            · exact Finset.subset_insert _ _
            · apply Finset.insert_subset
              · exact mem_pre.2 ⟨⟨d+1, c2a⟩, by simp, rfl⟩
              · exact pre_mono (by omega)
        · rw [if_neg c2]
          exact ⟨fun h' => absurd h' (by decide), fun h' => absurd h' (by decide)⟩
    · obtain ⟨hd', h1d, e1, s1⟩ := ih1 h
      unfold nstep
      rw [if_neg (by decide), if_pos rfl]
      by_cases c1 : y ⟨d, hd⟩ = x (Fin.ofNat p (d-1))
      · rw [if_pos c1]
        rw [ofNat_eq (by omega)] at c1
        have eq : pre (d+1) y = pre (d+1) x := by
          rw [hps, c1, e1, pre_two x h1d hd]
        refine ⟨fun _ => ⟨eq, fun j hj => ?_⟩, fun h' => absurd h' (by decide)⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 (Nat.lt_succ_of_le hj) with hj' | hj'
        · exact s1 j (by omega)
        · subst hj'
          refine ⟨?_, ?_⟩ <;> rw [eq]
          · exact pre_mono (by omega)
          · exact pre_mono (by omega)
      · rw [if_neg c1]
        exact ⟨fun h' => absurd h' (by decide), fun h' => absurd h' (by decide)⟩
    · unfold nstep
      rw [if_neg (by decide), if_neg (by decide)]
      exact ⟨fun h' => absurd h' (by decide), fun h' => absurd h' (by decide)⟩

theorem near_of_run {x : Fin p → Fin p} (hx : Function.Surjective x) {y : Fin p → Fin p}
    (h : run 0 (nstep x) y p = 0) : NearP x y := by
  have hxi := inj_of_surj hx
  obtain ⟨e, s⟩ := (nrun_inv hxi y p le_rfl).1 h
  rw [pre_full hx le_rfl] at e
  have hys : Function.Surjective y := by
    intro a
    have : a ∈ pre p y := by rw [e]; exact Finset.mem_univ a
    obtain ⟨i, _, hi⟩ := mem_pre.1 this
    exact ⟨i, hi⟩
  refine near_of_sand hxi (inj_of_surj hys) fun j => ?_
  by_cases hj : j ≤ p
  · exact s j hj
  · exact ⟨by rw [pre_full hys (show p ≤ j by omega)]; exact Finset.subset_univ _,
      by rw [pre_full hx (show p ≤ j + 1 by omega)]; exact Finset.subset_univ _⟩

theorem run_of_near {x : Fin p → Fin p} (hx : Function.Injective x) {y : Fin p → Fin p}
    (h : NearP x y) : run 0 (nstep x) y p = 0 := by
  obtain ⟨hy, hs⟩ := sand_of_near hx h
  have key : ∀ d, d ≤ p → (run 0 (nstep x) y d = 0 ∧ pre d y = pre d x) ∨
      (run 0 (nstep x) y d = 1 ∧ ∃ hd : d < p, 1 ≤ d ∧
        pre d y = insert (x ⟨d, hd⟩) (pre (d-1) x)) := by
    intro d
    induction d with
    | zero => intro _; exact Or.inl ⟨rfl, by rw [pre_zero, pre_zero]⟩
    | succ d ih =>
      intro hd
      have hps := pre_succ hd y
      have hc := notMem_pre hd hy
      rw [run_succ, ofNat_eq hd]
      rcases ih (by omega) with ⟨h0, e0⟩ | ⟨h1, hd', h1d, e1⟩
      · rw [h0]
        unfold nstep
        rw [if_pos rfl]
        have m : y ⟨d, hd⟩ ∈ pre (d+2) x := (hs (d+1)).2 (by rw [hps]; exact Finset.mem_insert_self _ _)
        obtain ⟨j, hj, hje⟩ := mem_pre.1 m
        have jd : d ≤ j.val := by
          by_contra hc'
          exact hc (by rw [e0]; exact mem_pre.2 ⟨j, by omega, hje⟩)
        rcases (by omega : j.val = d ∨ j.val = d + 1) with g | g
        · have : j = ⟨d, hd⟩ := Fin.ext g
          subst this
          rw [if_pos (by rw [ofNat_eq hd]; exact hje.symm)]
          exact Or.inl ⟨rfl, by rw [hps, ← hje, e0, pre_succ hd]⟩
        · have hj1 : d + 1 < p := by omega
          have : j = ⟨d+1, hj1⟩ := Fin.ext g
          subst this
          have ne : ¬ y ⟨d, hd⟩ = x (Fin.ofNat p d) := by
            rw [ofNat_eq hd, ← hje]
            intro e
            have := Fin.val_eq_of_eq (hx e)
            simp at this
          rw [if_neg ne, if_pos ⟨hj1, by rw [ofNat_eq hj1]; exact hje.symm⟩]
          exact Or.inr ⟨rfl, hj1, by omega, by rw [hps, ← hje, e0]; rfl⟩
      · rw [h1]
        unfold nstep
        rw [if_neg (by decide), if_pos rfl]
        have m : x ⟨d-1, by omega⟩ ∈ pre (d+1) y :=
          (hs (d+1)).1 (mem_pre.2 ⟨⟨d-1, by omega⟩, by simp; omega, rfl⟩)
        rw [hps, Finset.mem_insert, e1, Finset.mem_insert] at m
        have cx : y ⟨d, hd⟩ = x ⟨d-1, by omega⟩ := by
          rcases m with m | m | m
          · exact m.symm
          · have := Fin.val_eq_of_eq (hx m)
            simp at this
            omega
          · obtain ⟨i, hi, he⟩ := mem_pre.1 m
            have := Fin.val_eq_of_eq (hx he)
            simp at this
            omega
        rw [if_pos (by rw [ofNat_eq (by omega)]; exact cx)]
        exact Or.inl ⟨rfl, by rw [hps, cx, e1, pre_two x h1d hd]⟩
  rcases key p le_rfl with ⟨h0, _⟩ | ⟨_, hd, _⟩
  · exact h0
  · exact absurd hd (lt_irrefl p)

theorem near_iff_run {x : Fin p → Fin p} (hx : Function.Surjective x) (y : Fin p → Fin p) :
    NearP x y ↔ run 0 (nstep x) y p = 0 :=
  ⟨run_of_near (inj_of_surj hx), near_of_run hx⟩

theorem surj_of_near {x y : Fin p → Fin p} (hx : Function.Surjective x) (h : NearP x y) :
    Function.Surjective y :=
  surj_of_inj (sand_of_near (inj_of_surj hx) h).1

end PEqualNP.Outside.L_lib_2991.Wd

namespace PEqualNP.Outside.L_lib_2991.Wd

def masks (n : Nat) : Finset (Finset Nat) :=
  (Finset.range n).powerset.filter (fun A => ∀ i ∈ A, i + 1 ∉ A)

theorem mem_masks {n : Nat} {A : Finset Nat} :
    A ∈ masks n ↔ (∀ a ∈ A, a < n) ∧ ∀ i ∈ A, i + 1 ∉ A := by
  unfold masks
  rw [Finset.mem_filter, Finset.mem_powerset]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨fun a ha => Finset.mem_range.1 (h1 ha), h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨fun a ha => Finset.mem_range.2 (h1 a ha), h2⟩

theorem masks_succ2 (n : Nat) :
    masks (n+2) = masks (n+1) ∪ (masks n).image (insert (n+1)) := by
  ext A
  rw [Finset.mem_union, Finset.mem_image, mem_masks, mem_masks]
  constructor
  · rintro ⟨hs, hv⟩
    by_cases h : n + 1 ∈ A
    · right
      refine ⟨A.erase (n+1), mem_masks.2 ⟨fun a ha => ?_, fun i hi => ?_⟩, Finset.insert_erase h⟩
      · rw [Finset.mem_erase] at ha
        have := hs a ha.2
        have : a ≠ n := by
          intro hh
          rw [hh] at ha
          exact hv n ha.2 h
        omega
      · rw [Finset.mem_erase] at hi ⊢
        exact fun hh => hv i hi.2 hh.2
    · left
      refine ⟨fun a ha => ?_, hv⟩
      have := hs a ha
      have : a ≠ n + 1 := by
        intro hh
        rw [hh] at ha
        exact h ha
      omega
  · rintro (⟨hs, hv⟩ | ⟨A', hA', rfl⟩)
    · exact ⟨fun a ha => by have := hs a ha; omega, hv⟩
    · obtain ⟨hs, hv⟩ := mem_masks.1 hA'
      refine ⟨fun a ha => ?_, fun i hi => ?_⟩
      · rw [Finset.mem_insert] at ha
        rcases ha with rfl | ha
        · omega
        · have := hs a ha; omega
      · rw [Finset.mem_insert] at hi ⊢
        rintro (h | h)
        · rcases hi with rfl | hi
          · omega
          · have := hs i hi; omega
        · rcases hi with rfl | hi
          · have := hs _ h; omega
          · exact hv i hi h

theorem card_masks : ∀ n, (masks n).card = Nat.fib (n+2)
  | 0 => by decide
  | 1 => by decide
  | n+2 => by
    rw [masks_succ2, Finset.card_union_of_disjoint, Finset.card_image_of_injOn,
      card_masks (n+1), card_masks n]
    · rw [show n + 2 + 2 = n + 2 + 2 from rfl, Nat.fib_add_two (n := n+2)]
      rw [show n + 1 + 2 = n + 3 by omega, show n + 2 + 1 = n + 3 by omega]
      omega
    · intro A1 h1 A2 h2 e
      have n1 : n + 1 ∉ A1 := fun h => by have := (mem_masks.1 h1).1 _ h; omega
      have n2 : n + 1 ∉ A2 := fun h => by have := (mem_masks.1 h2).1 _ h; omega
      have := congrArg (fun s => Finset.erase s (n+1)) e
      rwa [Finset.erase_insert n1, Finset.erase_insert n2] at this
    · rw [Finset.disjoint_left]
      intro A hA hA'
      rw [Finset.mem_image] at hA'
      obtain ⟨A', _, rfl⟩ := hA'
      have := (mem_masks.1 hA).1 (n+1) (Finset.mem_insert_self _ _)
      omega

def tau (A : Finset Nat) (i : Nat) : Nat :=
  if i ∈ A then i + 1 else if i ≠ 0 ∧ i - 1 ∈ A then i - 1 else i

theorem tau_spec (A : Finset Nat) (i : Nat) :
    (i ∈ A ∧ tau A i = i + 1) ∨ (i ∉ A ∧ i ≠ 0 ∧ i - 1 ∈ A ∧ tau A i = i - 1) ∨
    (i ∉ A ∧ ¬ (i ≠ 0 ∧ i - 1 ∈ A) ∧ tau A i = i) := by
  unfold tau
  split_ifs with h1 h2
  · exact Or.inl ⟨h1, rfl⟩
  · exact Or.inr (Or.inl ⟨h1, h2.1, h2.2, rfl⟩)
  · exact Or.inr (Or.inr ⟨h1, h2, rfl⟩)

theorem tau_tau {A : Finset Nat} (hv : ∀ i ∈ A, i + 1 ∉ A) (i : Nat) : tau A (tau A i) = i := by
  rcases tau_spec A i with ⟨h1, e⟩ | ⟨h1, h2, h3, e⟩ | ⟨h1, h2, e⟩ <;> rw [e]
  · rcases tau_spec A (i+1) with ⟨g1, _⟩ | ⟨_, _, _, g⟩ | ⟨_, g2, _⟩
    · exact absurd g1 (hv i h1)
    · rw [g]; rfl
    · exact absurd ⟨by omega, by simpa using h1⟩ g2
  · rcases tau_spec A (i-1) with ⟨_, g⟩ | ⟨g1, _⟩ | ⟨g1, _⟩
    · rw [g]; omega
    · exact absurd h3 g1
    · exact absurd h3 g1
  · exact e

variable {p : Nat} [NeZero p]

theorem tau_lt {A : Finset Nat} (hA : A ∈ masks (p-1)) {i : Nat} (hi : i < p) : tau A i < p := by
  rcases tau_spec A i with ⟨h1, e⟩ | ⟨_, _, _, e⟩ | ⟨_, _, e⟩ <;> rw [e]
  · have := (mem_masks.1 hA).1 i h1; omega
  · omega
  · exact hi

def tauF {A : Finset Nat} (hA : A ∈ masks (p-1)) (i : Fin p) : Fin p :=
  ⟨tau A i.val, tau_lt hA i.isLt⟩

theorem tauF_inv {A : Finset Nat} (hA : A ∈ masks (p-1)) : Function.Involutive (tauF hA) := by
  intro i
  apply Fin.ext
  exact tau_tau (mem_masks.1 hA).2 i.val

theorem near_mask (x : Fin p → Fin p) {A : Finset Nat} (hA : A ∈ masks (p-1)) :
    NearP x (fun i => x (tauF hA i)) := by
  refine ⟨Function.Involutive.toPerm _ (tauF_inv hA), fun i => ?_, fun i => rfl⟩
  show Nat.dist (tau A i.val) i.val ≤ 1
  unfold Nat.dist
  rcases tau_spec A i.val with ⟨_, e⟩ | ⟨_, _, _, e⟩ | ⟨_, _, e⟩ <;> rw [e] <;> omega

noncomputable def ymask (x : Fin p → Fin p) (A : Finset Nat) : Fin p → Fin p := by
  classical
  exact if hA : A ∈ masks (p-1) then (fun i => x (tauF hA i)) else x

theorem ymask_eq (x : Fin p → Fin p) {A : Finset Nat} (hA : A ∈ masks (p-1)) :
    ymask x A = fun i => x (tauF hA i) := by
  unfold ymask
  rw [dif_pos hA]

theorem ymask_inj {x : Fin p → Fin p} (hx : Function.Injective x) :
    Set.InjOn (ymask x) (masks (p-1) : Set (Finset Nat)) := by
  intro A hA A' hA' e
  rw [Finset.mem_coe] at hA hA'
  rw [ymask_eq x hA, ymask_eq x hA'] at e
  have key : ∀ i : Nat, i < p → tau A i = tau A' i := by
    intro i hi
    have := congrFun e ⟨i, hi⟩
    exact Fin.val_eq_of_eq (hx this)
  have side : ∀ (A A' : Finset Nat), A ∈ masks (p-1) → (∀ i : Nat, i < p → tau A i = tau A' i) →
      ∀ i ∈ A, i ∈ A' := by
    intro A A' hA key i hi
    have hlt := (mem_masks.1 hA).1 i hi
    have k := key i (by omega)
    rcases tau_spec A i with ⟨_, e1⟩ | ⟨g, _⟩ | ⟨g, _⟩
    · rcases tau_spec A' i with ⟨g1, _⟩ | ⟨_, _, _, e2⟩ | ⟨_, _, e2⟩
      · exact g1
      · omega
      · omega
    · exact absurd hi g
    · exact absurd hi g
  ext i
  exact ⟨side A A' hA key i, side A' A hA' (fun i hi => (key i hi).symm) i⟩

theorem main (hp : p = 2 ∨ 4 ≤ p) (B : Finset (Fin p → Fin p)) :
    ((Rd B ∧ ∀ x ∈ B, Function.Surjective x) → B.card ≤ Nat.fib (p+1)) ∧
    ((Rd B ∧ ∀ x ∈ B, Function.Surjective x) ∧ B.card = Nat.fib (p+1) ↔
      ∃ x : Fin p → Fin p, Function.Surjective x ∧ ∀ y, y ∈ B ↔ NearP x y) := by
  refine ⟨fun ⟨hR, hs⟩ => bound hs (P2_of_Rd hp hR hs), ⟨?_, ?_⟩⟩
  · rintro ⟨⟨hR, hs⟩, hc⟩
    have hP := P2_of_Rd hp hR hs
    obtain ⟨x, hx, hnear⟩ := base hs hP hc (by omega)
    obtain ⟨S, hS⟩ : ∃ S : Finset (Fin p → Fin p), ∀ y, y ∈ S ↔ NearP x y := by
      classical
      exact ⟨Finset.univ.filter (fun y => NearP x y), fun y => by simp⟩
    have hRS : Rd S := ⟨0, nstep x, fun s => s = 0, fun y => (hS y).trans (near_iff_run hx y)⟩
    have hsS : ∀ y ∈ S, Function.Surjective y := fun y hy => surj_of_near hx ((hS y).1 hy)
    have cS := bound hsS (P2_of_Rd hp hRS hsS)
    have sub : B ⊆ S := fun y hy => (hS y).2 (hnear y hy)
    have eq := Finset.eq_of_subset_of_card_le sub (by omega)
    refine ⟨x, hx, fun y => ?_⟩
    rw [eq]
    exact hS y
  · rintro ⟨x, hx, hB⟩
    have hR : Rd B := ⟨0, nstep x, fun s => s = 0, fun y => (hB y).trans (near_iff_run hx y)⟩
    have hs : ∀ y ∈ B, Function.Surjective y := fun y hy => surj_of_near hx ((hB y).1 hy)
    refine ⟨⟨hR, hs⟩, le_antisymm (bound hs (P2_of_Rd hp hR hs)) ?_⟩
    have sub : (masks (p-1)).image (ymask x) ⊆ B := by
      intro y hy
      rw [Finset.mem_image] at hy
      obtain ⟨A, hA, rfl⟩ := hy
      rw [hB, ymask_eq x hA]
      exact near_mask x hA
    have := Finset.card_le_card sub
    rw [Finset.card_image_of_injOn (ymask_inj (inj_of_surj hx)), card_masks,
      show p - 1 + 2 = p + 1 by have := NeZero.ne p; omega] at this
    exact this

end PEqualNP.Outside.L_lib_2991.Wd

theorem PEqualNP.Outside.L_lib_2991 : (letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
∀ k : Nat,
  let n := k+1
  let p := 2*n
  let m := p
  let V := Fin m
  let h := 3*n
  let bottom := fun (i : Nat) => 1+i*(h+1)
  let fits := fun (holes : Nat) (names : Nat → Nat) =>
    let Y := bottom holes
    let live := fun (x y : Nat) => ∀ i < holes, ¬ (x=2 ∧ bottom i < y ∧ y < bottom i+h)
    let step := fun (a b : Fin 3) => if (a.val+1) % 3 = b.val then (1 : Int) else -1
    let ok := fun (f : Fin 5 → Fin (Y+1) → Fin 3) (name : Nat → Nat) (t : Nat) =>
      let c := fun (x y : Nat) => f (Fin.ofNat 5 x) (Fin.ofNat (Y+1) y)
      (∀ x ≤ 4, ∀ y ≤ Y,
        (¬ live x y → c x y = 0) ∧
        (live x y → (x < 4 → live (x+1) y → c x y ≠ c (x+1) y) ∧
          (y < Y → live x (y+1) → c x y ≠ c x (y+1)))) ∧
      (∀ x ≤ 4, x ≠ 2 →
        let b : Fin 3 := if x=0 ∨ x=4 then 1 else 0
        let u : Fin 3 := if x=0 ∨ x=4 then 0 else 1
        c x 0 = u ∧ c x Y = b ∧ ∀ i < holes, c x (bottom i) = b ∧ c x (bottom i+h) = u) ∧
      (∀ i < holes,
        let y := bottom i
        let rise :=
          (∑ x ∈ Finset.range 2, (step (c (1+x) y) (c (2+x) y) -
            step (c (1+x) (y+h)) (c (2+x) (y+h)))) +
          (∑ j ∈ Finset.range h, (step (c 3 (y+j)) (c 3 (y+j+1)) -
            step (c 1 (y+j)) (c 1 (y+j+1))))
        rise % (6*(p : Int)) = (6*((n : Int) - (name i : Int) + (t : Int))) % (6*(p : Int)))
    ∃ (f : Fin 5 → Fin (Y+1) → Fin 3) (t : Fin p), ok f names t.val
  let F := fun (x : V → Fin p) => fits m (fun i => (x (Fin.ofNat m i)).val)
  let Word := V → Fin p
  let reader := fun (q : Nat) (out : Word → Prop) =>
    ∃ (start : Fin q) (stepAt : Nat → Fin q → Fin p → Fin q) (reject : Fin q → Prop),
      ∀ x : Word, out x ↔ reject ((List.range p).foldl
        (fun state i => stepAt i state (x (Fin.ofNat p i))) start)
  let near := fun (x y : Word) => ∃ σ : Equiv.Perm V,
    (∀ i : V, Nat.dist (σ i).val i.val ≤ 1) ∧ ∀ i : V, y i = x (σ i)
  let soundFamily := fun (B : Finset Word) =>
    reader 3 (fun x => x ∈ B) ∧ ∀ x ∈ B, ¬ F x
  ∀ B : Finset Word,
    (soundFamily B → B.card ≤ Nat.fib (p+1)) ∧
    ((soundFamily B ∧ B.card = Nat.fib (p+1)) ↔
      ∃ x : Word, ¬ F x ∧ ∀ y : Word, y ∈ B ↔ near x y)) := by
  intro k n p m V h bottom fits F Word reader near soundFamily B
  haveI : NeZero p := ⟨by simp only [p, n]; omega⟩
  have hF : ∀ x : V → Fin p, ¬ F x ↔ Function.Surjective x := fun x =>
    (not_congr (PEqualNP.Outside.L_lib_2991.physIff k x)).trans not_not
  have M := PEqualNP.Outside.L_lib_2991.Wd.main (p := p)
    (by simp only [p, n]; omega) B
  have hS : soundFamily B ↔
      (PEqualNP.Outside.L_lib_2991.Wd.Rd B ∧ ∀ x ∈ B, Function.Surjective x) :=
    and_congr Iff.rfl (forall₂_congr fun x _ => hF x)
  refine ⟨fun hs => M.1 (hS.1 hs), (and_congr hS Iff.rfl).trans (M.2.trans ?_)⟩
  exact exists_congr fun x => and_congr (hF x).symm Iff.rfl
