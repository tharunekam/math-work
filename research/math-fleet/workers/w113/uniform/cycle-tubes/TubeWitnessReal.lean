import TubeWitnessCore
import H1Bridge
import Transport
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

namespace VegaCycleTubes.RealBridge
open W113Vega13
open scoped BigOperators
noncomputable section
set_option maxRecDepth 12000
set_option maxHeartbeats 0

abbrev V := Fin 13

/-- A numerical vector represents its coordinates in units of 1/d. -/
def scaled (d : Nat) (f : Nat → Nat) (i : V) : ℝ := (f i.val : ℝ) / (d : ℝ)

def units (slot : Nat) : Nat := 130 * denominator slot

def slotVector (slot : Nat) (f : Nat → Nat) : V → ℝ := scaled (units slot) f

def slotParameter (slot : Nat) : ℝ := (numerator slot : ℝ) / (denominator slot : ℝ)

/-- The primitive Nat recursion enumerates each Fin n exactly once in increasing order. -/
theorem sum_fin (n : Nat) (f : Nat → Nat) : (∑ i : Fin n, f i.val) = sum n f := by
  induction n with
  | zero => simp [sum, VegaC00Primitive.tabulateSum]
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    change (∑ i : Fin n, f i.val) + f n = sum n f + f n
    rw [ih]

theorem scaled_mass (d : Nat) (f : Nat → Nat) :
    (∑ i : V, scaled d f i) = (sum 13 f : ℝ) / (d : ℝ) := by
  rw [← sum_fin]
  simp only [scaled, Nat.cast_sum, Finset.sum_div]

private theorem sum13 {T : Type*} [AddCommMonoid T] (f : V → T) :
    (∑ i, f i) = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 + f 11 + f 12 := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, add_assoc] <;> rfl

private theorem val0 : (0 : V).val = 0 := rfl
private theorem val1 : (1 : V).val = 1 := rfl
private theorem val2 : (2 : V).val = 2 := rfl
private theorem val3 : (3 : V).val = 3 := rfl
private theorem val4 : (4 : V).val = 4 := rfl
private theorem val5 : (5 : V).val = 5 := rfl
private theorem val6 : (6 : V).val = 6 := rfl
private theorem val7 : (7 : V).val = 7 := rfl
private theorem val8 : (8 : V).val = 8 := rfl
private theorem val9 : (9 : V).val = 9 := rfl
private theorem val10 : (10 : V).val = 10 := rfl
private theorem val11 : (11 : V).val = 11 := rfl
private theorem val12 : (12 : V).val = 12 := rfl

private theorem row0 (g : Nat → Nat) :
    (∑ j : V, if FlatVega.graph 0 j then g j.val else 0) = neighborSum 0 g := by
  rw [sum13]
  simp only [if_neg (by decide : ¬ FlatVega.graph 0 0),
    if_neg (by decide : ¬ FlatVega.graph 0 1),
    if_pos (by decide : FlatVega.graph 0 2),
    if_pos (by decide : FlatVega.graph 0 3),
    if_neg (by decide : ¬ FlatVega.graph 0 4),
    if_pos (by decide : FlatVega.graph 0 5),
    if_neg (by decide : ¬ FlatVega.graph 0 6),
    if_neg (by decide : ¬ FlatVega.graph 0 7),
    if_pos (by decide : FlatVega.graph 0 8),
    if_neg (by decide : ¬ FlatVega.graph 0 9),
    if_neg (by decide : ¬ FlatVega.graph 0 10),
    if_neg (by decide : ¬ FlatVega.graph 0 11),
    if_neg (by decide : ¬ FlatVega.graph 0 12),
    val0, val1, val2, val3, val4, val5, val6, val7, val8, val9, val10, val11, val12, neighborSum, zero_add, add_zero, add_assoc] <;> rfl

private theorem row1 (g : Nat → Nat) :
    (∑ j : V, if FlatVega.graph 1 j then g j.val else 0) = neighborSum 1 g := by
  rw [sum13]
  simp only [if_neg (by decide : ¬ FlatVega.graph 1 0),
    if_neg (by decide : ¬ FlatVega.graph 1 1),
    if_neg (by decide : ¬ FlatVega.graph 1 2),
    if_pos (by decide : FlatVega.graph 1 3),
    if_pos (by decide : FlatVega.graph 1 4),
    if_pos (by decide : FlatVega.graph 1 5),
    if_neg (by decide : ¬ FlatVega.graph 1 6),
    if_neg (by decide : ¬ FlatVega.graph 1 7),
    if_pos (by decide : FlatVega.graph 1 8),
    if_neg (by decide : ¬ FlatVega.graph 1 9),
    if_neg (by decide : ¬ FlatVega.graph 1 10),
    if_neg (by decide : ¬ FlatVega.graph 1 11),
    if_neg (by decide : ¬ FlatVega.graph 1 12),
    val0, val1, val2, val3, val4, val5, val6, val7, val8, val9, val10, val11, val12, neighborSum, zero_add, add_zero, add_assoc] <;> rfl

private theorem row2 (g : Nat → Nat) :
    (∑ j : V, if FlatVega.graph 2 j then g j.val else 0) = neighborSum 2 g := by
  rw [sum13]
  simp only [if_pos (by decide : FlatVega.graph 2 0),
    if_neg (by decide : ¬ FlatVega.graph 2 1),
    if_neg (by decide : ¬ FlatVega.graph 2 2),
    if_neg (by decide : ¬ FlatVega.graph 2 3),
    if_pos (by decide : FlatVega.graph 2 4),
    if_neg (by decide : ¬ FlatVega.graph 2 5),
    if_pos (by decide : FlatVega.graph 2 6),
    if_neg (by decide : ¬ FlatVega.graph 2 7),
    if_neg (by decide : ¬ FlatVega.graph 2 8),
    if_pos (by decide : FlatVega.graph 2 9),
    if_neg (by decide : ¬ FlatVega.graph 2 10),
    if_neg (by decide : ¬ FlatVega.graph 2 11),
    if_neg (by decide : ¬ FlatVega.graph 2 12),
    val0, val1, val2, val3, val4, val5, val6, val7, val8, val9, val10, val11, val12, neighborSum, zero_add, add_zero, add_assoc] <;> rfl

private theorem row3 (g : Nat → Nat) :
    (∑ j : V, if FlatVega.graph 3 j then g j.val else 0) = neighborSum 3 g := by
  rw [sum13]
  simp only [if_pos (by decide : FlatVega.graph 3 0),
    if_pos (by decide : FlatVega.graph 3 1),
    if_neg (by decide : ¬ FlatVega.graph 3 2),
    if_neg (by decide : ¬ FlatVega.graph 3 3),
    if_neg (by decide : ¬ FlatVega.graph 3 4),
    if_neg (by decide : ¬ FlatVega.graph 3 5),
    if_pos (by decide : FlatVega.graph 3 6),
    if_neg (by decide : ¬ FlatVega.graph 3 7),
    if_neg (by decide : ¬ FlatVega.graph 3 8),
    if_pos (by decide : FlatVega.graph 3 9),
    if_neg (by decide : ¬ FlatVega.graph 3 10),
    if_neg (by decide : ¬ FlatVega.graph 3 11),
    if_neg (by decide : ¬ FlatVega.graph 3 12),
    val0, val1, val2, val3, val4, val5, val6, val7, val8, val9, val10, val11, val12, neighborSum, zero_add, add_zero, add_assoc] <;> rfl

private theorem row4 (g : Nat → Nat) :
    (∑ j : V, if FlatVega.graph 4 j then g j.val else 0) = neighborSum 4 g := by
  rw [sum13]
  simp only [if_neg (by decide : ¬ FlatVega.graph 4 0),
    if_pos (by decide : FlatVega.graph 4 1),
    if_pos (by decide : FlatVega.graph 4 2),
    if_neg (by decide : ¬ FlatVega.graph 4 3),
    if_neg (by decide : ¬ FlatVega.graph 4 4),
    if_neg (by decide : ¬ FlatVega.graph 4 5),
    if_neg (by decide : ¬ FlatVega.graph 4 6),
    if_pos (by decide : FlatVega.graph 4 7),
    if_neg (by decide : ¬ FlatVega.graph 4 8),
    if_neg (by decide : ¬ FlatVega.graph 4 9),
    if_pos (by decide : FlatVega.graph 4 10),
    if_neg (by decide : ¬ FlatVega.graph 4 11),
    if_neg (by decide : ¬ FlatVega.graph 4 12),
    val0, val1, val2, val3, val4, val5, val6, val7, val8, val9, val10, val11, val12, neighborSum, zero_add, add_zero, add_assoc] <;> rfl

private theorem row5 (g : Nat → Nat) :
    (∑ j : V, if FlatVega.graph 5 j then g j.val else 0) = neighborSum 5 g := by
  rw [sum13]
  simp only [if_pos (by decide : FlatVega.graph 5 0),
    if_pos (by decide : FlatVega.graph 5 1),
    if_neg (by decide : ¬ FlatVega.graph 5 2),
    if_neg (by decide : ¬ FlatVega.graph 5 3),
    if_neg (by decide : ¬ FlatVega.graph 5 4),
    if_neg (by decide : ¬ FlatVega.graph 5 5),
    if_pos (by decide : FlatVega.graph 5 6),
    if_neg (by decide : ¬ FlatVega.graph 5 7),
    if_neg (by decide : ¬ FlatVega.graph 5 8),
    if_neg (by decide : ¬ FlatVega.graph 5 9),
    if_pos (by decide : FlatVega.graph 5 10),
    if_pos (by decide : FlatVega.graph 5 11),
    if_neg (by decide : ¬ FlatVega.graph 5 12),
    val0, val1, val2, val3, val4, val5, val6, val7, val8, val9, val10, val11, val12, neighborSum, zero_add, add_zero, add_assoc] <;> rfl

private theorem row6 (g : Nat → Nat) :
    (∑ j : V, if FlatVega.graph 6 j then g j.val else 0) = neighborSum 6 g := by
  rw [sum13]
  simp only [if_neg (by decide : ¬ FlatVega.graph 6 0),
    if_neg (by decide : ¬ FlatVega.graph 6 1),
    if_pos (by decide : FlatVega.graph 6 2),
    if_pos (by decide : FlatVega.graph 6 3),
    if_neg (by decide : ¬ FlatVega.graph 6 4),
    if_pos (by decide : FlatVega.graph 6 5),
    if_neg (by decide : ¬ FlatVega.graph 6 6),
    if_pos (by decide : FlatVega.graph 6 7),
    if_neg (by decide : ¬ FlatVega.graph 6 8),
    if_neg (by decide : ¬ FlatVega.graph 6 9),
    if_neg (by decide : ¬ FlatVega.graph 6 10),
    if_neg (by decide : ¬ FlatVega.graph 6 11),
    if_pos (by decide : FlatVega.graph 6 12),
    val0, val1, val2, val3, val4, val5, val6, val7, val8, val9, val10, val11, val12, neighborSum, zero_add, add_zero, add_assoc] <;> rfl

private theorem row7 (g : Nat → Nat) :
    (∑ j : V, if FlatVega.graph 7 j then g j.val else 0) = neighborSum 7 g := by
  rw [sum13]
  simp only [if_neg (by decide : ¬ FlatVega.graph 7 0),
    if_neg (by decide : ¬ FlatVega.graph 7 1),
    if_neg (by decide : ¬ FlatVega.graph 7 2),
    if_neg (by decide : ¬ FlatVega.graph 7 3),
    if_pos (by decide : FlatVega.graph 7 4),
    if_neg (by decide : ¬ FlatVega.graph 7 5),
    if_pos (by decide : FlatVega.graph 7 6),
    if_neg (by decide : ¬ FlatVega.graph 7 7),
    if_pos (by decide : FlatVega.graph 7 8),
    if_neg (by decide : ¬ FlatVega.graph 7 9),
    if_neg (by decide : ¬ FlatVega.graph 7 10),
    if_pos (by decide : FlatVega.graph 7 11),
    if_neg (by decide : ¬ FlatVega.graph 7 12),
    val0, val1, val2, val3, val4, val5, val6, val7, val8, val9, val10, val11, val12, neighborSum, zero_add, add_zero, add_assoc] <;> rfl

private theorem row8 (g : Nat → Nat) :
    (∑ j : V, if FlatVega.graph 8 j then g j.val else 0) = neighborSum 8 g := by
  rw [sum13]
  simp only [if_pos (by decide : FlatVega.graph 8 0),
    if_pos (by decide : FlatVega.graph 8 1),
    if_neg (by decide : ¬ FlatVega.graph 8 2),
    if_neg (by decide : ¬ FlatVega.graph 8 3),
    if_neg (by decide : ¬ FlatVega.graph 8 4),
    if_neg (by decide : ¬ FlatVega.graph 8 5),
    if_neg (by decide : ¬ FlatVega.graph 8 6),
    if_pos (by decide : FlatVega.graph 8 7),
    if_neg (by decide : ¬ FlatVega.graph 8 8),
    if_pos (by decide : FlatVega.graph 8 9),
    if_neg (by decide : ¬ FlatVega.graph 8 10),
    if_neg (by decide : ¬ FlatVega.graph 8 11),
    if_pos (by decide : FlatVega.graph 8 12),
    val0, val1, val2, val3, val4, val5, val6, val7, val8, val9, val10, val11, val12, neighborSum, zero_add, add_zero, add_assoc] <;> rfl

private theorem row9 (g : Nat → Nat) :
    (∑ j : V, if FlatVega.graph 9 j then g j.val else 0) = neighborSum 9 g := by
  rw [sum13]
  simp only [if_neg (by decide : ¬ FlatVega.graph 9 0),
    if_neg (by decide : ¬ FlatVega.graph 9 1),
    if_pos (by decide : FlatVega.graph 9 2),
    if_pos (by decide : FlatVega.graph 9 3),
    if_neg (by decide : ¬ FlatVega.graph 9 4),
    if_neg (by decide : ¬ FlatVega.graph 9 5),
    if_neg (by decide : ¬ FlatVega.graph 9 6),
    if_neg (by decide : ¬ FlatVega.graph 9 7),
    if_pos (by decide : FlatVega.graph 9 8),
    if_neg (by decide : ¬ FlatVega.graph 9 9),
    if_pos (by decide : FlatVega.graph 9 10),
    if_pos (by decide : FlatVega.graph 9 11),
    if_neg (by decide : ¬ FlatVega.graph 9 12),
    val0, val1, val2, val3, val4, val5, val6, val7, val8, val9, val10, val11, val12, neighborSum, zero_add, add_zero, add_assoc] <;> rfl

private theorem row10 (g : Nat → Nat) :
    (∑ j : V, if FlatVega.graph 10 j then g j.val else 0) = neighborSum 10 g := by
  rw [sum13]
  simp only [if_neg (by decide : ¬ FlatVega.graph 10 0),
    if_neg (by decide : ¬ FlatVega.graph 10 1),
    if_neg (by decide : ¬ FlatVega.graph 10 2),
    if_neg (by decide : ¬ FlatVega.graph 10 3),
    if_pos (by decide : FlatVega.graph 10 4),
    if_pos (by decide : FlatVega.graph 10 5),
    if_neg (by decide : ¬ FlatVega.graph 10 6),
    if_neg (by decide : ¬ FlatVega.graph 10 7),
    if_neg (by decide : ¬ FlatVega.graph 10 8),
    if_pos (by decide : FlatVega.graph 10 9),
    if_neg (by decide : ¬ FlatVega.graph 10 10),
    if_neg (by decide : ¬ FlatVega.graph 10 11),
    if_pos (by decide : FlatVega.graph 10 12),
    val0, val1, val2, val3, val4, val5, val6, val7, val8, val9, val10, val11, val12, neighborSum, zero_add, add_zero, add_assoc] <;> rfl

private theorem row11 (g : Nat → Nat) :
    (∑ j : V, if FlatVega.graph 11 j then g j.val else 0) = neighborSum 11 g := by
  rw [sum13]
  simp only [if_neg (by decide : ¬ FlatVega.graph 11 0),
    if_neg (by decide : ¬ FlatVega.graph 11 1),
    if_neg (by decide : ¬ FlatVega.graph 11 2),
    if_neg (by decide : ¬ FlatVega.graph 11 3),
    if_neg (by decide : ¬ FlatVega.graph 11 4),
    if_pos (by decide : FlatVega.graph 11 5),
    if_neg (by decide : ¬ FlatVega.graph 11 6),
    if_pos (by decide : FlatVega.graph 11 7),
    if_neg (by decide : ¬ FlatVega.graph 11 8),
    if_pos (by decide : FlatVega.graph 11 9),
    if_neg (by decide : ¬ FlatVega.graph 11 10),
    if_neg (by decide : ¬ FlatVega.graph 11 11),
    if_pos (by decide : FlatVega.graph 11 12),
    val0, val1, val2, val3, val4, val5, val6, val7, val8, val9, val10, val11, val12, neighborSum, zero_add, add_zero, add_assoc] <;> rfl

private theorem row12 (g : Nat → Nat) :
    (∑ j : V, if FlatVega.graph 12 j then g j.val else 0) = neighborSum 12 g := by
  rw [sum13]
  simp only [if_neg (by decide : ¬ FlatVega.graph 12 0),
    if_neg (by decide : ¬ FlatVega.graph 12 1),
    if_neg (by decide : ¬ FlatVega.graph 12 2),
    if_neg (by decide : ¬ FlatVega.graph 12 3),
    if_neg (by decide : ¬ FlatVega.graph 12 4),
    if_neg (by decide : ¬ FlatVega.graph 12 5),
    if_pos (by decide : FlatVega.graph 12 6),
    if_neg (by decide : ¬ FlatVega.graph 12 7),
    if_pos (by decide : FlatVega.graph 12 8),
    if_neg (by decide : ¬ FlatVega.graph 12 9),
    if_pos (by decide : FlatVega.graph 12 10),
    if_pos (by decide : FlatVega.graph 12 11),
    if_neg (by decide : ¬ FlatVega.graph 12 12),
    val0, val1, val2, val3, val4, val5, val6, val7, val8, val9, val10, val11, val12, neighborSum, zero_add, add_zero, add_assoc] <;> rfl

/-- Each of the thirteen hand-written neighborhoods agrees on arbitrary input. -/
theorem original_neighbor (i : V) (g : Nat → Nat) :
    (∑ j : V, if FlatVega.graph i j then g j.val else 0) = neighborSum i.val g := by
  fin_cases i
  · exact row0 g
  · exact row1 g
  · exact row2 g
  · exact row3 g
  · exact row4 g
  · exact row5 g
  · exact row6 g
  · exact row7 g
  · exact row8 g
  · exact row9 g
  · exact row10 g
  · exact row11 g
  · exact row12 g

theorem original_mixed_nat (f g : Nat → Nat) :
    (∑ i : V, ∑ j : V, if FlatVega.graph i j then f i.val * g j.val else 0) = sparseMixed f g := by
  calc
    _ = ∑ i : V, f i.val * (∑ j : V, if FlatVega.graph i j then g j.val else 0) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      by_cases h : FlatVega.graph i j <;> simp [h]
    _ = ∑ i : V, f i.val * neighborSum i.val g := by simp_rw [original_neighbor]
    _ = sparseMixed f g := sum_fin 13 (fun i => f i * neighborSum i g)

/-- The integer sparse product is the actual ordered bilinear form, including mixed slots. -/
theorem form_scaled (leftDen rightDen : Nat) (f g : Nat → Nat) :
    VegaTransport.form FlatVega.graph (scaled leftDen f) (scaled rightDen g) =
      (sparseMixed f g : ℝ) / ((leftDen : ℝ) * (rightDen : ℝ)) := by
  rw [← original_mixed_nat f g]
  unfold VegaTransport.form
  simp only [Nat.cast_sum, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : FlatVega.graph i j
  · simp only [if_pos h, scaled, Nat.cast_mul, div_mul_div_comm]
  · simp only [if_neg h, Nat.cast_zero, zero_div]

private theorem both_true {a b : Bool} : both a b = true ↔ a = true ∧ b = true := by
  cases a <;> cases b <;> decide

private theorem every_at (n : Nat) (p : Nat → Bool) :
    every n p = true → ∀ i, i < n → p i = true := by
  induction n with
  | zero =>
    intro _ i hi
    omega
  | succ n ih =>
    intro h i hi
    change both (every n p) (p n) = true at h
    obtain ⟨hprev, hlast⟩ := both_true.mp h
    by_cases he : i = n
    · simpa only [he] using hlast
    · exact ih hprev i (by omega)

theorem denominator_pos : (slot : Nat) → Nat.lt 0 (denominator slot)
  | 0 => Nat.zero_lt_succ 0
  | 1 => Nat.zero_lt_succ 37
  | 2 => Nat.zero_lt_succ 27
  | 3 => Nat.zero_lt_succ 17
  | .succ (.succ (.succ (.succ _))) => Nat.zero_lt_succ 0

theorem units_pos (slot : Nat) : 0 < units slot :=
  Nat.mul_pos (by decide : 0 < 130) (denominator_pos slot)

/-- A checked fit supplies both exact real masses and every pointwise box bound. -/
theorem fits_real {mask slot : Nat} {f : Nat → Nat} (h : fits mask slot f = true) :
    (∑ i : V, slotVector slot (cap mask slot) i) = 1 ∧
    (∑ i : V, slotVector slot f i) = 1 / 2 ∧
    ∀ i : V, 0 ≤ slotVector slot f i ∧ slotVector slot f i ≤ slotVector slot (cap mask slot) i := by
  change both (Nat.beq (sum 13 (cap mask slot)) (130 * denominator slot))
    (both (Nat.beq (sum 13 f) (65 * denominator slot))
      (every 13 (fun i => Nat.ble (f i) (cap mask slot i)))) = true at h
  obtain ⟨hc, hr⟩ := both_true.mp h
  obtain ⟨hf, hbox⟩ := both_true.mp hr
  have hcap : sum 13 (cap mask slot) = units slot := Nat.eq_of_beq_eq_true hc
  have hh : 2 * sum 13 f = units slot := by
    rw [Nat.eq_of_beq_eq_true hf]
    unfold units
    omega
  have hd : 0 < (units slot : ℝ) := by exact_mod_cast units_pos slot
  have hh' : (2 : ℝ) * (sum 13 f : ℝ) = (units slot : ℝ) := by exact_mod_cast hh
  refine ⟨?_, ?_, ?_⟩
  · change (∑ i : V, scaled (units slot) (cap mask slot) i) = 1
    rw [scaled_mass, hcap, div_self hd.ne']
  · change (∑ i : V, scaled (units slot) f i) = 1 / 2
    rw [scaled_mass, div_eq_iff hd.ne']
    linarith
  · intro i
    have hs : f i.val ≤ cap mask slot i.val := Nat.le_of_ble_eq_true (every_at _ _ hbox i.val i.isLt)
    exact ⟨div_nonneg (Nat.cast_nonneg _) hd.le,
      div_le_div_of_nonneg_right (by exact_mod_cast hs) hd.le⟩

/-- The normalized primitive capacity is the actual balanced-cycle to uniform ray. -/
theorem cap_is_ray (mask slot : Nat) (hs : slot ≤ 4) (i : V) :
    slotVector slot (cap mask slot) i =
      (1 - slotParameter slot) * (if bit mask i.val then (1 / 5 : ℝ) else 0) +
        slotParameter slot * (1 / 13) := by
  interval_cases slot <;> cases h : bit mask i.val <;>
    norm_num [slotVector, scaled, units, cap, slotParameter, numerator, denominator, h]

#print axioms sum_fin
#print axioms original_neighbor
#print axioms form_scaled
#print axioms fits_real
#print axioms cap_is_ray

end
end VegaCycleTubes.RealBridge
