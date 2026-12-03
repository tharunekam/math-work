import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.Separable
import Mathlib.RingTheory.Polynomial.Wronskian
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Data.Complex.Basic
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Tactic.NormNum


namespace MobiusAlignment

open Polynomial
open scoped Polynomial

variable {K : Type*} [Field K] [IsAlgClosed K]

theorem coprime_iff_no_common_root (A B : K[X]) :
    IsCoprime A B ↔ ∀ z : K, A.eval z ≠ 0 ∨ B.eval z ≠ 0 := by
  simpa only [Polynomial.coe_aeval_eq_eval] using
    Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed K K A B

/-- The only exceptional pencil parameters occur at images of critical
points of the rational function A/B. -/
theorem finite_inseparable_pencil (A B : K[X]) (hAB : IsCoprime A B)
    (hW : wronskian A B ≠ 0) :
    {c : K | ¬ (A - C c * B).Separable}.Finite := by
  classical
  apply ((Polynomial.finite_setOfPred_isRoot hW).image
    (fun z : K => A.eval z / B.eval z)).subset
  intro c hc
  change ¬ (A - C c * B).Separable at hc
  rw [Polynomial.separable_def, coprime_iff_no_common_root] at hc
  push Not at hc
  obtain ⟨z, hz, hd⟩ := hc
  simp only [eval_sub, eval_mul, eval_C] at hz
  simp only [map_sub, derivative_C_mul, eval_sub, eval_mul, eval_C] at hd
  have hB : B.eval z ≠ 0 := by
    intro hzero
    have hA : A.eval z = 0 := by simpa [hzero] using hz
    exact ((coprime_iff_no_common_root A B).mp hAB z).elim (· hA) (· hzero)
  have hz' : A.eval z = c * B.eval z := sub_eq_zero.mp hz
  have hd' : A.derivative.eval z = c * B.derivative.eval z := sub_eq_zero.mp hd
  refine ⟨z, ?_, (div_eq_iff hB).mpr hz'⟩
  change (wronskian A B).eval z = 0
  simp only [wronskian, eval_sub, eval_mul, hz', hd']
  ring

theorem finite_inseparable_pencil_of_pos_degree [CharZero K]
    (A B : K[X]) (hAB : IsCoprime A B) (hA : 0 < A.natDegree) :
    {c : K | ¬ (A - C c * B).Separable}.Finite := by
  apply finite_inseparable_pencil A B hAB
  intro h
  exact (Polynomial.derivative_ne_zero.mpr (Nat.ne_of_gt hA))
    ((hAB.wronskian_eq_zero_iff.mp h).1)

/-- One can simultaneously exclude an arbitrary prescribed finite set of parameters. -/
theorem exists_separable_pencil_avoiding [CharZero K] (A B : K[X])
    (hAB : IsCoprime A B) (hA : 0 < A.natDegree)
    (bad : Set K) (hbad : bad.Finite) :
    ∃ c : K, (A - C c * B).Separable ∧ c ∉ bad := by
  classical
  obtain ⟨c, hc⟩ := ((finite_inseparable_pencil_of_pos_degree A B hAB hA).union hbad).exists_notMem
  exact ⟨c, by simpa using hc⟩

noncomputable def rootSetEquivFin (H : K[X]) (hH : H.Separable) :
    H.rootSet K ≃ Fin H.natDegree :=
  Fintype.equivFinOfCardEq <|
    Polynomial.card_rootSet_eq_natDegree hH (IsAlgClosed.splits _)

end MobiusAlignment
namespace MobiusAlignment

open Polynomial
open scoped Polynomial

variable {K : Type*} [Field K] [IsAlgClosed K]

theorem finite_noncoprime_pencil (A B R : K[X]) (hAB : IsCoprime A B) (hR : R ≠ 0) :
    {c : K | ¬ IsCoprime (A - C c * B) R}.Finite := by
  classical
  apply ((Polynomial.finite_setOfPred_isRoot hR).image
    (fun z : K => A.eval z / B.eval z)).subset
  intro c hc
  change ¬ IsCoprime (A - C c * B) R at hc
  rw [coprime_iff_no_common_root] at hc
  push Not at hc
  obtain ⟨z, hz, hr⟩ := hc
  simp only [eval_sub, eval_mul, eval_C] at hz
  have hB : B.eval z ≠ 0 := by
    intro hzero
    have hA : A.eval z = 0 := by simpa [hzero] using hz
    exact ((coprime_iff_no_common_root A B).mp hAB z).elim (· hA) (· hzero)
  exact ⟨z, hr, (div_eq_iff hB).mpr (sub_eq_zero.mp hz)⟩

end MobiusAlignment

namespace MobiusAlignment

open Polynomial
open scoped Polynomial

noncomputable def evalZeroEquivFin {K : Type*} [Field K] [IsAlgClosed K]
    (H : K[X]) (hH : H.Separable) : {z : K // H.eval z = 0} ≃ Fin H.natDegree :=
  (Equiv.subtypeEquivRight (fun z : K => by
    simpa only [Polynomial.coe_aeval_eq_eval] using
      (Polynomial.mem_rootSet_of_ne hH.ne_zero (S := K) (a := z)).symm)).trans
    (rootSetEquivFin H hH)

end MobiusAlignment

namespace MobiusAlignment

open Polynomial
open scoped Polynomial

noncomputable def gramOfPolynomial (n : ℕ) (P : ℂ[X]) : ℂ[X] :=
  C ((n : ℂ) - 1) * P.derivative ^ 2 - C (n : ℂ) * P * P.derivative.derivative

noncomputable def sparseBase (k : ℕ) : ℂ[X] := X ^ (k + 4) + X ^ (k + 2)

theorem natDegree_sparseBase (k : ℕ) : (sparseBase k).natDegree = k + 4 := by
  unfold sparseBase
  rw [natDegree_add_eq_left_of_natDegree_lt, natDegree_X_pow]
  simp only [natDegree_X_pow]
  omega

theorem monic_sparseBase (k : ℕ) : (sparseBase k).Monic := by
  unfold sparseBase
  apply Polynomial.Monic.add_of_left (monic_X_pow _)
  simp only [degree_X_pow]
  exact_mod_cast (by omega : k + 2 < k + 4)

set_option maxHeartbeats 1400000 in
theorem gram_sparseBase (k : ℕ) :
    gramOfPolynomial (k + 4) (sparseBase k) =
      C (-2 * ((k : ℂ) + 4)) * X ^ (2*k+4) +
      C (2 * ((k : ℂ) + 2)) * X ^ (2*k+2) := by
  have hd : (sparseBase k).derivative =
      C ((k+4 : ℕ) : ℂ) * X^(k+3) + C ((k+2 : ℕ) : ℂ) * X^(k+1) := by
    simp only [sparseBase, map_add, derivative_X_pow,
      show k+4-1 = k+3 by omega, show k+2-1 = k+1 by omega]
  have hdd : (sparseBase k).derivative.derivative =
      C (((k+4 : ℕ) : ℂ) * (k+3 : ℕ)) * X^(k+2) +
      C (((k+2 : ℕ) : ℂ) * (k+1 : ℕ)) * X^k := by
    rw [hd, map_add, derivative_C_mul_X_pow, derivative_C_mul_X_pow]
    simp only [show k+3-1 = k+2 by omega, show k+1-1 = k by omega]
  rw [gramOfPolynomial, hdd, hd, sparseBase]
  simp only [show 2*k = k+k by omega, pow_add, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one,
    map_sub, map_mul, map_add, map_neg, map_natCast, map_ofNat, map_one, pow_one]
  ring

theorem natDegree_gram_sparseBase (k : ℕ) :
    (gramOfPolynomial (k + 4) (sparseBase k)).natDegree = 2*k + 4 := by
  rw [gram_sparseBase]
  have ha : -2 * ((k : ℂ) + 4) ≠ 0 := by
    norm_num
    exact_mod_cast (by omega : k + 4 ≠ 0)
  rw [natDegree_add_eq_left_of_natDegree_lt, natDegree_C_mul ha, natDegree_X_pow]
  rw [natDegree_C_mul ha, natDegree_X_pow]
  apply lt_of_le_of_lt (natDegree_mul_le ..)
  simp only [natDegree_C, natDegree_X_pow, zero_add]
  omega

end MobiusAlignment
namespace MobiusAlignment

open Polynomial
open scoped Polynomial

theorem sparse_perturb_degree (k : ℕ) (a c : ℂ) :
    (sparseBase k + C a * X + C c : ℂ[X]).natDegree = k + 4 := by
  have h₁ : (C a * X : ℂ[X]).natDegree ≤ 1 := by
    simpa using (natDegree_mul_le (p := C a) (q := (X : ℂ[X])))
  have h₂ : (sparseBase k + C a * X).natDegree = k + 4 := by
    rw [natDegree_add_eq_left_of_natDegree_lt, natDegree_sparseBase]
    rw [natDegree_sparseBase]
    omega
  rw [natDegree_add_eq_left_of_natDegree_lt, h₂]
  simp [h₂]

theorem sparse_perturb_monic (k : ℕ) (a c : ℂ) :
    (sparseBase k + C a * X + C c : ℂ[X]).Monic := by
  rw [Monic, Polynomial.leadingCoeff,
    sparse_perturb_degree, coeff_add, coeff_add]
  have h₁ : (C a * X : ℂ[X]).coeff (k+4) = 0 := by
    apply coeff_eq_zero_of_natDegree_lt
    apply lt_of_le_of_lt (natDegree_mul_le ..)
    simp
  have h₂ : (C c : ℂ[X]).coeff (k+4) = 0 := by simp
  rw [h₁, h₂, add_zero, add_zero, ← natDegree_sparseBase, coeff_natDegree]
  exact monic_sparseBase _

/-- Perturbing the linear and constant coefficients only affects terms below
the leading term of the Gram polynomial. -/
theorem gram_sparse_perturb_degree (k : ℕ) (a c : ℂ) :
    (gramOfPolynomial (k+4) (sparseBase k + C a * X + C c)).natDegree = 2*k+4 := by
  let B := sparseBase k
  let E : ℂ[X] := C a * X + C c
  let m : ℂ := (k : ℂ) + 4
  have hE : E.natDegree ≤ 1 := by
    apply (natDegree_add_le ..).trans
    apply max_le
    · simpa using (natDegree_mul_le (p := C a) (q := (X : ℂ[X])))
    · simp
  have hd : E.derivative = C a := by simp [E]
  have hsplit : gramOfPolynomial (k+4) (B+E) = gramOfPolynomial (k+4) B +
      (C (m-1) * (2 * C a * B.derivative + C a ^ 2) -
        C m * E * B.derivative.derivative) := by
    simp only [gramOfPolynomial, map_add, hd, derivative_C, add_zero]
    simp only [m, Nat.cast_add, Nat.cast_ofNat]
    ring
  have hdB : B.derivative.natDegree = k+3 := by
    simp [B, natDegree_sparseBase, natDegree_derivative]
  have hdB₂ : B.derivative.derivative.natDegree = k+2 := by
    rw [natDegree_derivative, hdB]
    omega
  have hC (z : ℂ) (g : ℂ[X]) : (C z * g).natDegree ≤ g.natDegree := by
    simpa using natDegree_mul_le (p := C z) (q := g)
  have hpart₁ : (2 * C a * B.derivative : ℂ[X]).natDegree ≤ k+3 := by
    change (C 2 * C a * B.derivative : ℂ[X]).natDegree ≤ _
    rw [← map_mul]
    simpa only [hdB] using hC (2*a) B.derivative
  have hpart₂ : ((C a : ℂ[X])^2).natDegree ≤ k+3 := by
    rw [← map_pow]
    simp
  have hpart₃ : (C m * E * B.derivative.derivative).natDegree ≤ k+3 := by
    apply (natDegree_mul_le ..).trans
    have h := (hC m E).trans hE
    omega
  have hsmall : (C (m-1) * (2 * C a * B.derivative + C a ^ 2) -
        C m * E * B.derivative.derivative).natDegree ≤ k+3 := by
    refine (natDegree_sub_le ..).trans (max_le ?_ hpart₃)
    exact (hC _ _).trans ((natDegree_add_le ..).trans (max_le hpart₁ hpart₂))
  change (gramOfPolynomial (k+4) (B + C a * X + C c)).natDegree = _
  rw [add_assoc, show C a * X + C c = E by rfl, hsplit, natDegree_add_eq_left_of_natDegree_lt]
  · exact natDegree_gram_sparseBase k
  · change _ < (gramOfPolynomial (k+4) (sparseBase k)).natDegree
    rw [natDegree_gram_sparseBase]
    omega

end MobiusAlignment
namespace MobiusAlignment

open Polynomial
open scoped Polynomial

theorem exists_separable_gram (n : ℕ) (hn : 4 ≤ n) :
    ∃ P : ℂ[X], P.Monic ∧ P.natDegree = n ∧ P.Separable ∧
      (gramOfPolynomial n P).Separable ∧
      (gramOfPolynomial n P).natDegree = 2*n-4 := by
  classical
  obtain ⟨k, rfl⟩ : ∃ k, n = k+4 := ⟨n-4, by omega⟩
  let B := sparseBase k
  have degB : B.natDegree = k+4 := natDegree_sparseBase k
  have degB₂ : B.derivative.derivative.natDegree = k+2 := by
    rw [natDegree_derivative, natDegree_derivative, degB]
    omega
  have neB₂ : B.derivative.derivative ≠ 0 := by
    intro h
    simp [h] at degB₂
  obtain ⟨a, ha⟩ := (finite_noncoprime_pencil B.derivative 1 B.derivative.derivative
    isCoprime_one_right neB₂).exists_notMem
  have hB : IsCoprime (B.derivative - C a) B.derivative.derivative := by
    simpa only [Set.mem_ofPred_eq, mul_one, not_not] using ha
  let A := B + C (-a) * X
  have hAdeg : A.natDegree = k+4 := by
    simpa [A, B] using sparse_perturb_degree k (-a) 0
  have dA : A.derivative = B.derivative - C a := by simp [A, derivative_C_mul_X, sub_eq_add_neg]
  have ddA : A.derivative.derivative = B.derivative.derivative := by simp [dA]
  have hAd : IsCoprime A.derivative A.derivative.derivative := by rwa [ddA, dA]
  let G := gramOfPolynomial (k+4) A
  let N : ℂ := k+4
  have hN : N ≠ 0 := by dsimp [N]; exact_mod_cast (by omega : k+4 ≠ 0)
  have hN' : N-1 ≠ 0 := by
    dsimp [N]
    have h : (k:ℂ)+4-1 = ((k+3:ℕ):ℂ) := by push_cast; ring
    rw [h]
    exact_mod_cast (by omega : k+3 ≠ 0)
  have hGdeg : G.natDegree = 2*k+4 := by
    simpa [G, A, B] using gram_sparse_perturb_degree k (-a) 0
  have hcop : IsCoprime G (-(C N * A.derivative.derivative)) := by
    apply (coprime_iff_no_common_root ..).mpr
    intro z
    by_cases hz : A.derivative.derivative.eval z = 0
    · left
      have hp := ((coprime_iff_no_common_root ..).mp hAd z).resolve_right (not_not.mpr hz)
      simpa [G, gramOfPolynomial, N, hz, hN', hp] using
        (mul_ne_zero hN' (pow_ne_zero 2 hp))
    · right
      simpa only [eval_neg, eval_mul, eval_C, neg_ne_zero] using mul_ne_zero hN hz
  have hbad := finite_inseparable_pencil_of_pos_degree A 1 isCoprime_one_right (by omega)
  obtain ⟨c, hG, hc⟩ := exists_separable_pencil_avoiding G _ hcop (by omega) _ hbad
  have hPsep : (A - C c).Separable := by
    simpa only [Set.mem_ofPred_eq, not_not, mul_one] using hc
  have hP (c : ℂ) : A - C c = sparseBase k + C (-a) * X + C (-c) := by
    simp [A, B, sub_eq_add_neg]
  refine ⟨A-C c, ?_, ?_, hPsep, ?_, ?_⟩
  · rw [hP]; exact sparse_perturb_monic .. 
  · rw [hP]; exact sparse_perturb_degree ..
  · have hh : gramOfPolynomial (k+4) (A - C c) = G - C c * (-(C N * A.derivative.derivative)) := by
      simp only [G, gramOfPolynomial, map_sub, derivative_C, sub_zero, Nat.cast_add,
        Nat.cast_ofNat, N]
      ring
    exact hh.symm ▸ hG
  · rw [hP, gram_sparse_perturb_degree]
    omega

end MobiusAlignment
namespace MobiusAlignment

open Polynomial
open scoped Polynomial

noncomputable def pencilCritical (L Q : ℂ[X]) : ℂ[X] :=
  C 2 * L.derivative * Q - L * Q.derivative

private theorem natDegree_euler_remainder (Q : ℂ[X]) (m : ℕ) (hm : Q.natDegree = m+1) :
    (C ((m+1:ℕ):ℂ) * Q - X*Q.derivative).natDegree ≤ m := by
  let E := C ((m+1:ℕ):ℂ) * Q - X*Q.derivative
  have hzero : E.coeff (m+1) = 0 := by
    simp only [E, coeff_sub, coeff_C_mul, coeff_X_mul, coeff_derivative, Nat.cast_succ]
    ring
  have U : E.natDegree ≤ m+1 := by
    refine (natDegree_sub_le ..).trans (max_le ?_ ?_)
    · simpa only [natDegree_C, zero_add, hm] using (natDegree_mul_le (p := C ((m+1:ℕ):ℂ)) (q := Q))
    · simpa [natDegree_derivative, hm, Nat.add_comm] using
        (natDegree_mul_le (p := (X : ℂ[X])) (q := Q.derivative))
  change E.natDegree ≤ m
  by_contra! h
  have he : E.natDegree = m+1 := by omega
  have hn : E ≠ 0 := by intro hz; simp [hz] at he
  exact (leadingCoeff_ne_zero.mpr hn) (by simpa only [← coeff_natDegree, he] using hzero)

private theorem exists_shift_full_degree (Q : ℂ[X]) (D : ℕ) (hD : 2 ≤ D)
    (hQ : Q.natDegree = 2*D) :
    ∃ s : ℂ, Q.derivative.eval s ≠ 0 ∧
      (C ((2*D:ℕ):ℂ) * Q - (X-C s) * Q.derivative).natDegree = 2*D-1 := by
  let j := 2*D-1
  have hj : j+1 = 2*D := by dsimp [j]; omega
  have dq : Q.derivative.natDegree = j := by rw [natDegree_derivative, hQ]
  have hq : Q.derivative ≠ 0 := by
    exact derivative_ne_zero.mpr (by omega)
  have hz : Q.derivative.coeff j ≠ 0 := by rw [← dq, coeff_natDegree]; exact leadingCoeff_ne_zero.mpr hq
  let E : ℂ[X] := C ((2*D:ℕ):ℂ) * Q - X * Q.derivative
  have hE : E.natDegree ≤ j := by
    dsimp [E]
    rw [← hj]
    exact natDegree_euler_remainder Q j (hQ.trans hj.symm)
  let forbidden := -E.coeff j / Q.derivative.coeff j
  obtain ⟨s, hs⟩ := ((finite_setOfPred_isRoot hq).union (Set.finite_singleton forbidden)).exists_notMem
  have hs₁ : Q.derivative.eval s ≠ 0 := fun hx => hs (Or.inl hx)
  have hs₂ : s ≠ forbidden := fun hx => hs (Or.inr hx)
  refine ⟨s, hs₁, ?_⟩
  have hep : C ((2*D:ℕ):ℂ) * Q - (X-C s) * Q.derivative = E + C s * Q.derivative := by
    dsimp [E]; ring
  rw [hep]
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · apply (natDegree_add_le ..).trans (max_le hE ?_)
    simpa only [natDegree_C, zero_add, dq] using natDegree_mul_le (p := C s) (q := Q.derivative)
  · rw [coeff_add, coeff_C_mul]
    intro h
    apply hs₂
    exact (eq_div_iff hz).mpr (by linear_combination h)

end MobiusAlignment
namespace MobiusAlignment

open Polynomial
open scoped Polynomial

theorem exists_separable_critical (Q P : ℂ[X]) (D : ℕ) (hD : 2 ≤ D)
    (hQ : Q.natDegree = 2*D) (hSep : Q.Separable) (hP : P ≠ 0) :
    ∃ L : ℂ[X], L.natDegree = D ∧
      (pencilCritical L Q).natDegree = 3*D-2 ∧
      (pencilCritical L Q).Separable ∧ IsCoprime (pencilCritical L Q) P ∧
      IsCoprime (pencilCritical L Q) Q ∧ IsCoprime (pencilCritical L Q) L := by
  classical
  obtain ⟨s, hs, hsdeg⟩ := exists_shift_full_degree Q D hD hQ
  let T : ℂ[X] := X-C s
  let M := T^D
  let H := pencilCritical M Q
  have hTdeg : T.natDegree = 1 := by simp [T]
  have degM : M.natDegree = D := by simp [M, natDegree_pow, hTdeg]
  have dM : M.derivative = C (D:ℂ) * T^(D-1) := by
    simp [M, T, derivative_pow, mul_comm, mul_left_comm]
  have factor : H = T^(D-1) * (C ((2*D:ℕ):ℂ)*Q - T*Q.derivative) := by
    have hM : M = T^(D-1) * T := by
      change T^D = _
      rw [← pow_succ, show D-1+1 = D by omega]
    dsimp only [H, pencilCritical]
    rw [dM, hM]
    simp only [Nat.cast_mul, Nat.cast_ofNat, map_mul]
    ring
  have degH : H.natDegree = 3*D-2 := by
    rw [factor, natDegree_mul]
    · rw [natDegree_pow, hTdeg, hsdeg]
      omega
    · apply pow_ne_zero
      exact X_sub_C_ne_zero s
    · intro hzero
      change (_ - T * _).natDegree = _ at hsdeg
      rw [hzero, natDegree_zero] at hsdeg
      omega
  have hHQ : IsCoprime H (-Q.derivative) := by
    apply (coprime_iff_no_common_root ..).mpr
    intro z
    by_cases hz : Q.derivative.eval z = 0
    · left
      have hqz : Q.eval z ≠ 0 :=
        ((coprime_iff_no_common_root ..).mp hSep z).resolve_right (not_not.mpr hz)
      have htz : z-s ≠ 0 := fun h => hs ((sub_eq_zero.mp h) ▸ hz)
      have hDn : (D:ℂ) ≠ 0 := by exact_mod_cast (by omega : D ≠ 0)
      simp [H, pencilCritical, hz, dM, T, hDn, htz, hqz]
    · right; simpa using hz
  let badP := {b : ℂ | ¬ IsCoprime (H - C b * (-Q.derivative)) P}
  let badQ := {b : ℂ | ¬ IsCoprime (M - C b * 1) Q}
  let badL := {b : ℂ | ¬(M - C b * 1).Separable}
  have hfP : badP.Finite := finite_noncoprime_pencil _ _ _ hHQ hP
  have hfQ : badQ.Finite := finite_noncoprime_pencil _ _ _ isCoprime_one_right hSep.ne_zero
  have hfL : badL.Finite := finite_inseparable_pencil_of_pos_degree _ _ isCoprime_one_right (by omega)
  obtain ⟨b, hHsep, hb⟩ := exists_separable_pencil_avoiding H _ hHQ (by omega)
    ((badP ∪ badQ) ∪ badL) ((hfP.union hfQ).union hfL)
  let L := M - C b
  have hconst : pencilCritical L Q = H - C b * (-Q.derivative) := by
    simp only [L, H, pencilCritical, map_sub, derivative_C, sub_zero]
    ring
  have copP : IsCoprime (pencilCritical L Q) P := by
    rw [hconst]
    by_contra h
    exact hb (Or.inl (Or.inl h))
  have copQ : IsCoprime L Q := by
    by_contra h
    exact hb (Or.inl (Or.inr (by simpa [badQ, L] using h)))
  have sepL : L.Separable := by
    by_contra h
    exact hb (Or.inr (by simpa [badL, L] using h))
  refine ⟨L, ?_, ?_, hconst.symm ▸ hHsep, copP, ?_, ?_⟩
  · change (M - C b).natDegree = D
    rw [natDegree_sub_eq_left_of_natDegree_lt, degM]
    simp [degM]; omega
  · rw [hconst, natDegree_sub_eq_left_of_natDegree_lt, degH]
    have hb₁ := natDegree_mul_le (p := C b) (q := -Q.derivative)
    simp only [natDegree_C, zero_add, natDegree_neg, natDegree_derivative, hQ] at hb₁
    omega
  · apply (coprime_iff_no_common_root ..).mpr
    intro z
    by_cases hz : Q.eval z = 0
    · left
      have hx := ((coprime_iff_no_common_root ..).mp copQ z).resolve_right (not_not.mpr hz)
      have hy := ((coprime_iff_no_common_root ..).mp hSep z).resolve_left (not_not.mpr hz)
      simp [pencilCritical, hz, hx, hy]
    · exact Or.inr hz
  · apply (coprime_iff_no_common_root ..).mpr
    intro z
    by_cases hz : L.eval z = 0
    · left
      have hx := ((coprime_iff_no_common_root ..).mp copQ z).resolve_left (not_not.mpr hz)
      have hy := ((coprime_iff_no_common_root ..).mp sepL z).resolve_left (not_not.mpr hz)
      simp [pencilCritical, hz, hx, hy]
    · exact Or.inr hz

end MobiusAlignment
