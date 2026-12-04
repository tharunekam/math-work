import OMAStatements.S_oeis_a401119
import FleetResearch.W23.A401119.FiberScaling
import Mathlib

/-! A binary degree-six factor gives an exclusion in every degree six times
an odd integer. The packed power table is validated by its one-step recurrence.
Canonical problem oeis-a401119 is attributed to @max-otc. -/

namespace MathFleet.W23.A401119

open Polynomial

noncomputable def binarySixFactor : (ZMod 2)[X] := X ^ 6 - (X ^ 5 + 1)

def binarySixDecode (u : ℕ) (i : Fin 6) : ZMod 2 := (u / 2 ^ i.val : ℕ)

def binarySixOne : Fin 6 → ZMod 2 := ![1, 0, 0, 0, 0, 0]

def binarySixShift (v : Fin 6 → ZMod 2) : Fin 6 → ZMod 2 :=
  ![v 5, v 0, v 1, v 2, v 3, v 4 + v 5]

def binarySixEval {K : Type*} [CommRing K] (ι : ZMod 2 →+* K) (x : K)
    (v : Fin 6 → ZMod 2) : K :=
  ι (v 0) + ι (v 1) * x + ι (v 2) * x ^ 2 + ι (v 3) * x ^ 3 +
    ι (v 4) * x ^ 4 + ι (v 5) * x ^ 5

theorem binary_six_eval_add {K : Type*} [CommRing K] (ι : ZMod 2 →+* K) (x : K)
    (v w : Fin 6 → ZMod 2) :
    binarySixEval ι x (v + w) = binarySixEval ι x v + binarySixEval ι x w := by
  simp only [binarySixEval, Pi.add_apply, map_add]
  ring

theorem binary_six_eval_shift {K : Type*} [CommRing K] (ι : ZMod 2 →+* K) (x : K)
    (hx : x ^ 6 = x ^ 5 + 1) (v : Fin 6 → ZMod 2) :
    binarySixEval ι x (binarySixShift v) = x * binarySixEval ι x v := by
  change ι (v 5) + ι (v 0) * x + ι (v 1) * x ^ 2 + ι (v 2) * x ^ 3 +
    ι (v 3) * x ^ 4 + ι (v 4 + v 5) * x ^ 5 = x * _
  rw [map_add]
  unfold binarySixEval
  linear_combination -(ι (v 5)) * hx

def binary63Index (d : ℕ) : Fin 63 := ⟨d % 63, Nat.mod_lt _ (by decide)⟩

def binary63PowerTable (r : Fin 63) : (Fin 6 → ZMod 2) × (Fin 6 → ZMod 2) :=
  (binarySixDecode (([1, 2, 4, 8, 16, 32, 33, 35, 39, 47, 63, 31, 62, 29, 58, 21, 42, 53, 11, 22, 44, 57, 19, 38, 45, 59, 23, 46, 61, 27, 54, 13, 26, 52, 9, 18, 36, 41, 51, 7, 14, 28, 56, 17, 34, 37, 43, 55, 15, 30, 60, 25, 50, 5, 10, 20, 40, 49, 3, 6, 12, 24, 48] : List ℕ).getD r.val 0),
   binarySixDecode (([1, 3, 5, 15, 17, 51, 52, 61, 38, 11, 29, 39, 8, 24, 40, 25, 43, 28, 36, 13, 23, 57, 42, 31, 33, 2, 6, 10, 30, 34, 7, 9, 27, 45, 22, 58, 47, 16, 48, 49, 50, 55, 56, 41, 26, 46, 19, 53, 62, 35, 4, 12, 20, 60, 37, 14, 18, 54, 59, 44, 21, 63, 32] : List ℕ).getD r.val 0))

theorem binary63_table_zero :
    (binary63PowerTable 0).1 = binarySixOne ∧ (binary63PowerTable 0).2 = binarySixOne := by
  constructor <;> funext i <;> fin_cases i <;> decide +kernel

set_option maxRecDepth 3000 in
set_option maxHeartbeats 1500000 in
theorem binary63_table_step : ∀ (r : Fin 63) (i : Fin 6),
    (binary63PowerTable (r + 1)).1 i = binarySixShift (binary63PowerTable r).1 i ∧
    (binary63PowerTable (r + 1)).2 i =
      (binarySixShift (binary63PowerTable r).2 + (binary63PowerTable r).2) i := by
  decide +kernel

theorem binary63_eval_powers {K : Type*} [CommRing K] (ι : ZMod 2 →+* K) (x : K)
    (hx : x ^ 6 = x ^ 5 + 1) (d : ℕ) :
    binarySixEval ι x (binary63PowerTable (binary63Index d)).1 = x ^ d ∧
    binarySixEval ι x (binary63PowerTable (binary63Index d)).2 = (x + 1) ^ d := by
  induction d with
  | zero =>
    rw [show binary63Index 0 = 0 from rfl, binary63_table_zero.1, binary63_table_zero.2]
    have h : binarySixEval ι x binarySixOne = 1 := by
      change ι 1 + ι 0 * x + ι 0 * x ^ 2 + ι 0 * x ^ 3 + ι 0 * x ^ 4 + ι 0 * x ^ 5 = 1
      simp
    simp [h]
  | succ d ih =>
    have hi : binary63Index (d + 1) = binary63Index d + 1 := by
      apply Fin.ext
      change (d + 1) % 63 = (d % 63 + 1) % 63
      simp only [Nat.mod_add_mod]
    rw [hi]
    have h1 := funext (fun i => (binary63_table_step (binary63Index d) i).1)
    have h2 := funext (fun i => (binary63_table_step (binary63Index d) i).2)
    rw [h1, h2, binary_six_eval_add, binary_six_eval_shift ι x hx,
      binary_six_eval_shift ι x hx, ih.1, ih.2, pow_succ, pow_succ]
    constructor <;> ring

def binary63ForbiddenResidues : List ℕ :=
  [0, 1, 2, 4, 8, 11, 16, 21, 22, 23, 25, 29, 32, 37, 42, 43, 44, 46, 50, 53, 58]

def binary63DifferenceWord (r : Fin 63) : Fin 6 → ZMod 2 :=
  (binary63PowerTable r).2 + (binary63PowerTable r).1

set_option maxRecDepth 3000 in
set_option maxHeartbeats 1500000 in
theorem binary63_residue_table : ∀ r : Fin 63, r.val ∈ binary63ForbiddenResidues ↔
    ∀ i : Fin 6, binary63DifferenceWord (4 * r) i = binary63DifferenceWord r i := by
  decide +kernel

theorem binary63_eval_difference {K : Type*} [CommRing K] (ι : ZMod 2 →+* K) (x : K)
    (hx : x ^ 6 = x ^ 5 + 1) (d : ℕ) :
    binarySixEval ι x (binary63DifferenceWord (binary63Index d)) =
      (x + 1) ^ d + x ^ d := by
  rw [binary63DifferenceWord, binary_six_eval_add,
    (binary63_eval_powers ι x hx d).1, (binary63_eval_powers ι x hx d).2]

theorem binary_fourth_add {K : Type*} [CommRing K] (ι : ZMod 2 →+* K) (a b : K) :
    (a + b) ^ 4 = a ^ 4 + b ^ 4 := by
  have hh : (1 : K) + 1 = 0 := by
    simpa only [map_add, map_one, map_zero] using
      congrArg ι (by decide : (1 : ZMod 2) + 1 = 0)
  have h2 (u v : K) : (u + v) ^ 2 = u ^ 2 + v ^ 2 := by
    linear_combination (u * v) * hh
  calc
    (a + b) ^ 4 = ((a + b) ^ 2) ^ 2 := by ring
    _ = (a ^ 2 + b ^ 2) ^ 2 := by rw [h2]
    _ = (a ^ 2) ^ 2 + (b ^ 2) ^ 2 := h2 _ _
    _ = a ^ 4 + b ^ 4 := by ring

theorem binary63_fixed_difference {K : Type*} [CommRing K] (ι : ZMod 2 →+* K) (x : K)
    (hx : x ^ 6 = x ^ 5 + 1) (d : ℕ) (hd : d % 63 ∈ binary63ForbiddenResidues) :
    ((x + 1) ^ d + x ^ d) ^ 4 = (x + 1) ^ d + x ^ d := by
  have hw := funext ((binary63_residue_table (binary63Index d)).mp
    (show (binary63Index d).val ∈ binary63ForbiddenResidues from hd))
  have hc : (binary63Index (4 * d)) = 4 * (binary63Index d) := by
    apply Fin.ext
    change (4 * d) % 63 = (4 * (d % 63)) % 63
    simp only [Nat.mul_mod_mod]
  have he := congrArg (binarySixEval ι x) hw
  rw [← hc, binary63_eval_difference ι x hx (4 * d),
    binary63_eval_difference ι x hx d] at he
  rw [binary_fourth_add ι, ← pow_mul, ← pow_mul, Nat.mul_comm d 4]
  exact he

theorem binary_six_root_relation :
    (AdjoinRoot.root binarySixFactor) ^ 6 = (AdjoinRoot.root binarySixFactor) ^ 5 + 1 := by
  apply sub_eq_zero.mp
  have h := AdjoinRoot.mk_self (f := binarySixFactor)
  change AdjoinRoot.mk binarySixFactor (X ^ 6 - (X ^ 5 + 1)) = 0 at h
  simpa only [map_sub, map_pow, map_add, AdjoinRoot.mk_X, map_one] using h

theorem binary_six_factor_field_dvd {n : ℕ} (h6 : 6 ∣ n) :
    binarySixFactor ∣ binaryFieldPolynomial n := by
  have hf : binarySixFactor ∣ binaryFieldPolynomial 6 := by
    apply AdjoinRoot.mk_eq_zero.mp
    rw [binaryFieldPolynomial, map_sub, map_pow, AdjoinRoot.mk_X, sub_eq_zero]
    let x := AdjoinRoot.root binarySixFactor
    let ι := AdjoinRoot.of binarySixFactor
    have h64 := (binary63_eval_powers ι x binary_six_root_relation 64).1
    have h1 := (binary63_eval_powers ι x binary_six_root_relation 1).1
    have he : binary63Index 64 = 1 := by decide
    rw [he] at h64
    exact h64.symm.trans (h1.trans (pow_one x))
  exact hf.trans (dvd_pow_pow_sub_self_of_dvd h6)

theorem binary_six_factor_derivative_dvd (d : ℕ) (hd : d % 63 ∈ binary63ForbiddenResidues) :
    binarySixFactor ∣ binaryDerivativeFixedPolynomial 2 d := by
  apply AdjoinRoot.mk_eq_zero.mp
  rw [binaryDerivativeFixedPolynomial, map_sub, map_pow, sub_eq_zero]
  simp only [binaryDerivativePolynomial, map_add, map_pow, AdjoinRoot.mk_X, map_one]
  exact binary63_fixed_difference (AdjoinRoot.of binarySixFactor)
    (AdjoinRoot.root binarySixFactor) binary_six_root_relation d hd

theorem binary_six_factor_not_dvd_small : ¬ binarySixFactor ∣ binaryFieldPolynomial 2 := by
  intro h
  have hf : binarySixFactor.natDegree = 6 := by
    unfold binarySixFactor
    compute_degree!
  have hs : (binaryFieldPolynomial 2).natDegree = 4 :=
    FiniteField.X_pow_card_sub_X_natDegree_eq (ZMod 2) (by decide : 1 < (4 : ℕ))
  have hs0 : binaryFieldPolynomial 2 ≠ 0 :=
    FiniteField.X_pow_card_sub_X_ne_zero (ZMod 2) (by decide : 1 < (4 : ℕ))
  have hle := natDegree_le_of_dvd h hs0
  omega

theorem diffUnif_gt_four_of_mod63_residue {n r d : ℕ} (hn : n ≠ 0)
    (hnr : n = 6 * r) (hr : Odd r) (hd : d % 63 ∈ binary63ForbiddenResidues) :
    4 < OMA.S_oeis_a401119.diffUnif n d := by
  have h6 : 6 ∣ n := ⟨r, hnr⟩
  have he : 2 * (3 * r) = n := by rw [hnr]; ring
  have ho : Odd (3 * r) := (by decide : Odd (3 : ℕ)).mul hr
  exact diffUnif_gt_four_of_binary_factor hn he ho binarySixFactor
    (binary_six_factor_field_dvd h6) (binary_six_factor_derivative_dvd d hd)
    binary_six_factor_not_dvd_small

end MathFleet.W23.A401119
