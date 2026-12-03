import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Algebra.Polynomial.Degree.IsMonicOfDegree
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace MobiusAlignment

open Polynomial Finset
open scoped Polynomial BigOperators

noncomputable section

variable {R : Type*} [CommRing R] {n : ℕ}

def nodePoly (x : Fin n → R) : R[X] := Lagrange.nodal univ x

def omitPoly (x : Fin n → R) (i : Fin n) : R[X] := Lagrange.nodal (univ.erase i) x

def centeredNumer (x y : Fin n → R) : R[X] :=
  ∑ i, C ((n : R) * y i - ∑ j, y j) * omitPoly x i

def gram (x : Fin n → R) : R[X] :=
  C (n : R) * (∑ i, (omitPoly x i)^2) - (∑ i, omitPoly x i)^2

def criticalPoly (x y : Fin n → R) : R[X] :=
  C (2 : R) * (centeredNumer x y).derivative * gram x -
    centeredNumer x y * (gram x).derivative

theorem nodePoly_factor (x : Fin n → R) (i : Fin n) :
    nodePoly x = (X - C (x i)) * omitPoly x i :=
  Lagrange.nodal_eq_mul_nodal_erase (mem_univ i)

theorem nodePoly_derivative (x : Fin n → R) :
    (nodePoly x).derivative = ∑ i, omitPoly x i :=
  Lagrange.derivative_nodal

theorem omitPoly_eval_self (x : Fin n → R) (i : Fin n) :
    (omitPoly x i).eval (x i) = ∏ j ∈ univ.erase i, (x i - x j) :=
  Lagrange.eval_nodal

theorem omitPoly_eval_other (x : Fin n → R) {i j : Fin n} (h : j ≠ i) :
    (omitPoly x i).eval (x j) = 0 :=
  Lagrange.eval_nodal_at_node (mem_erase.mpr ⟨h, mem_univ j⟩)

theorem node_mul_omit_derivative (x : Fin n → R) (i : Fin n) :
    nodePoly x * (omitPoly x i).derivative =
      (nodePoly x).derivative * omitPoly x i - (omitPoly x i)^2 := by
  rw [nodePoly_factor x i, derivative_mul, derivative_X_sub_C]
  ring

theorem node_mul_second_derivative (x : Fin n → R) :
    nodePoly x * (nodePoly x).derivative.derivative =
      (nodePoly x).derivative^2 - ∑ i, (omitPoly x i)^2 := by
  calc
    _ = ∑ i, nodePoly x * (omitPoly x i).derivative := by
      rw [nodePoly_derivative, map_sum, mul_sum]
    _ = ∑ i, ((nodePoly x).derivative * omitPoly x i - (omitPoly x i)^2) := by
      exact sum_congr rfl fun i _ => node_mul_omit_derivative x i
    _ = _ := by rw [sum_sub_distrib, ← mul_sum, ← nodePoly_derivative, pow_two]

theorem gram_identity (x : Fin n → R) :
    gram x = (C (n : R) - 1) * (nodePoly x).derivative^2 -
      C (n : R) * nodePoly x * (nodePoly x).derivative.derivative := by
  rw [gram, ← nodePoly_derivative, mul_assoc, node_mul_second_derivative]
  ring

variable {K : Type*} [Field K] [CharZero K]

theorem exists_centeredNumer_eq (hn : 2 ≤ n) (x : Fin n → K) (hx : Function.Injective x)
    (f : K[X]) (hf : f.natDegree ≤ n - 2) : ∃ y : Fin n → K, centeredNumer x y = f := by
  classical
  let w : Fin n → K := fun i => f.eval (x i) / (omitPoly x i).eval (x i)
  have hnK : (n : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hd : f.degree < (univ : Finset (Fin n)).card := by
    rw [card_univ, Fintype.card_fin]
    exact lt_of_le_of_lt Polynomial.degree_le_natDegree (by exact_mod_cast (show f.natDegree < n by omega))
  have hcoeff := Lagrange.coeff_eq_sum hx.injOn hd
  have hzero : ∑ i, w i = 0 := by
    simpa [w, omitPoly_eval_self, coeff_eq_zero_of_natDegree_lt (show f.natDegree < n - 1 by omega)] using hcoeff.symm
  refine ⟨fun i => w i / n, ?_⟩
  have hsum : ∑ j, w j / (n : K) = 0 := by simp only [div_eq_mul_inv, ← Finset.sum_mul, hzero, zero_mul]
  calc
    centeredNumer x (fun i => w i / n) = ∑ i, C (w i) * omitPoly x i := by
      simp [centeredNumer, hsum, mul_div_cancel₀ _ hnK]
    _ = Lagrange.interpolate univ x (fun i => f.eval (x i)) := by
      rw [Lagrange.interpolate_eq_nodalWeight_mul_nodal_div_X_sub_C]
      refine sum_congr rfl fun i _ => ?_
      rw [← Lagrange.nodal_erase_eq_nodal_div (mem_univ i), Lagrange.nodalWeight_eq_eval_nodal_erase_inv]
      simp only [w, omitPoly, div_eq_mul_inv, map_mul]
      ring
    _ = f := (Lagrange.eq_interpolate hx.injOn hd).symm

theorem omit_monic_degree [Nontrivial R] (x : Fin n → R) (i : Fin n) :
    (omitPoly x i).IsMonicOfDegree (n-1) :=
  ⟨by simp [omitPoly, card_erase_of_mem], Lagrange.nodal_monic⟩

theorem shifted_omit_degree [Nontrivial R] (hn : 2 ≤ n) (x : Fin n → R) (i : Fin n) :
    (omitPoly x i - X ^ (n-1)).natDegree ≤ n-2 := by
  have h := (omit_monic_degree x i).natDegree_sub_X_pow (by omega : n-1 ≠ 0)
  omega

theorem centeredNumer_natDegree_le [Nontrivial R] (hn : 2 ≤ n) (x y : Fin n → R) :
    (centeredNumer x y).natDegree ≤ n-2 := by
  let w := fun i => (n : R) * y i - ∑ j, y j
  have hw : ∑ i, w i = 0 := by simp [w, sum_sub_distrib, ← mul_sum, nsmul_eq_mul]
  have hx : centeredNumer x y = ∑ i, C (w i) * (omitPoly x i - X ^ (n-1)) := by
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, ← map_sum, hw, map_zero, zero_mul, sub_zero]
    rfl
  rw [hx]
  exact natDegree_sum_le_of_forall_le _ _ fun i _ =>
    (natDegree_C_mul_le ..).trans (shifted_omit_degree hn x i)

theorem variance_translation {S : Type*} [CommRing S] (a : Fin n → S) (b : S) :
    (n : S) * (∑ i, (a i - b)^2) - (∑ i, (a i - b))^2 =
      (n : S) * (∑ i, (a i)^2) - (∑ i, a i)^2 := by
  simp only [sub_sq, sum_add_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum, sum_const,
    card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

theorem gram_natDegree_le [Nontrivial R] (hn : 2 ≤ n) (x : Fin n → R) :
    (gram x).natDegree ≤ 2 * (n-2) := by
  let u := fun i => omitPoly x i - X ^ (n-1)
  have du : ∀ i, (u i).natDegree ≤ n-2 := shifted_omit_degree hn x
  have hx : gram x = (n : R[X]) * (∑ i, (u i)^2) - (∑ i, u i)^2 := by
    simpa only [gram, map_natCast, u] using (variance_translation (omitPoly x) (X^(n-1))).symm
  have ds : (∑ i, u i).natDegree ≤ n-2 := natDegree_sum_le_of_forall_le _ _ fun i _ => du i
  have ds2 : (∑ i, (u i)^2).natDegree ≤ 2*(n-2) :=
    natDegree_sum_le_of_forall_le _ _ fun i _ => (natDegree_pow_le).trans (by nlinarith [du i])
  rw [hx]
  apply (natDegree_sub_le ..).trans
  apply max_le
  · have h := natDegree_C_mul_le (n : R) (∑ i, (u i)^2)
    rw [map_natCast] at h
    exact h.trans ds2
  · exact (natDegree_pow_le).trans (by nlinarith)

theorem weighted_derivative_natDegree_le (L Q : R[X]) (d : ℕ) (hd : 1 ≤ d)
    (hL : L.natDegree ≤ d) (hQ : Q.natDegree ≤ 2*d) :
    (C 2 * L.derivative * Q - L * Q.derivative).natDegree ≤ 3*d-2 := by
  have da : L.derivative.natDegree ≤ d-1 :=
    (natDegree_derivative_le _).trans (Nat.sub_le_sub_right hL _)
  have db : Q.derivative.natDegree ≤ 2*d-1 :=
    (natDegree_derivative_le _).trans (Nat.sub_le_sub_right hQ _)
  have A := (natDegree_C_mul_le (2:R) L.derivative).trans da
  have B₁ := natDegree_mul_le.trans (Nat.add_le_add A hQ)
  have B₂ := natDegree_mul_le.trans (Nat.add_le_add hL db)
  have B := (natDegree_sub_le (C (2:R) * L.derivative * Q) (L * Q.derivative)).trans
    (max_le (le_trans B₁ (by omega : d-1+2*d ≤ 3*d-1))
      (le_trans B₂ (by omega : d+(2*d-1) ≤ 3*d-1)))
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro k hk
  rcases eq_or_lt_of_le (show 3*d-1 ≤ k by omega) with rfl | hl
  · rw [coeff_sub]
    rw [show 3*d-1 = (d-1)+(2*d) by omega, coeff_mul_add_eq_of_natDegree_le A hQ,
      show d-1+2*d = d+(2*d-1) by omega, coeff_mul_add_eq_of_natDegree_le hL db,
      coeff_C_mul, coeff_derivative, coeff_derivative]
    simp only [show d-1+1 = d by omega, show 2*d-1+1 = 2*d by omega, Nat.cast_mul, Nat.cast_ofNat]
    ring
  · exact coeff_eq_zero_of_natDegree_lt (B.trans_lt hl)

theorem criticalPoly_natDegree_le [Nontrivial R] (hn : 4 ≤ n) (x y : Fin n → R) :
    (criticalPoly x y).natDegree ≤ 3*n-8 := by
  have h := weighted_derivative_natDegree_le (centeredNumer x y) (gram x) (n-2)
    (by omega) (centeredNumer_natDegree_le (by omega) x y) (gram_natDegree_le (by omega) x)
  simpa only [criticalPoly, show 3*(n-2)-2 = 3*n-8 by omega] using h

end

end MobiusAlignment
