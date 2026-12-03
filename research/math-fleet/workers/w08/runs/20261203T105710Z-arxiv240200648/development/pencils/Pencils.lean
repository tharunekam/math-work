import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.Separable
import Mathlib.RingTheory.Polynomial.Wronskian
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

namespace MobiusAlignment

open Polynomial
open scoped Polynomial

variable {K : Type*} [Field K] [IsAlgClosed K]

theorem coprime_iff_no_common_root (A B : K[X]) :
    IsCoprime A B ↔ ∀ z : K, A.eval z ≠ 0 ∨ B.eval z ≠ 0 := by
  simpa only [Polynomial.aeval_def, Polynomial.eval₂_id] using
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
    simpa only [Polynomial.aeval_def, Polynomial.eval₂_id] using
      (Polynomial.mem_rootSet_of_ne hH.ne_zero (S := K) (a := z)).symm)).trans
    (rootSetEquivFin H hH)

end MobiusAlignment
