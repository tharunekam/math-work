import FiveSmoothPointPair
import Mathlib.RingTheory.DedekindDomain.Factorization

open Polynomial
open scoped nonZeroDivisors

namespace BealCM.FiveFibre.ProjectiveCorrespondence
open IntegralTower GeometricOdd
noncomputable section

def affineConjugateNorm {k : Type*} [Field k] (P : k[X]) :
    Ideal (doubleCover P) →* Ideal (doubleCover P) where
  toFun I := I * I.map (starRingEnd (doubleCover P))
  map_one' := by simp
  map_mul' I J := by simp only [Ideal.map_mul]; ac_rfl

/-- Actual prime factorization computes a monic abscissa norm for
every finite divisor on the smooth geometric affine curve. -/
theorem ideal_conjugate_norm_degree
    {k : Type*} [Field k] [IsAlgClosed k]
    (P : k[X]) [IsDedekindDomain (doubleCover P)]
    (smooth : ∀ u v : k, v ^ 2 = P.eval u →
      P.derivative.eval u ≠ 0 ∨ 2 * v ≠ 0)
    (I : Ideal (doubleCover P)) (nonzero : I ≠ ⊥) :
    ∃ H : k[X], H.Monic ∧
      H.natDegree = (UniqueFactorizationMonoid.normalizedFactors I).card ∧
      affineConjugateNorm P I =
        Ideal.span {algebraMap k[X] (doubleCover P) H} := by
  have factors (l : Multiset (Ideal (doubleCover P)))
      (maximal : ∀ M ∈ l, M.IsMaximal) :
      ∃ H : k[X], H.Monic ∧ H.natDegree = l.card ∧
        affineConjugateNorm P l.prod =
          Ideal.span {algebraMap k[X] (doubleCover P) H} := by
    induction l using Multiset.induction_on with
    | empty => exact ⟨1, monic_one, by simp, by simp⟩
    | cons M l ih =>
        have : M.IsMaximal := maximal M (by simp)
        obtain ⟨u, v, point, rfl⟩ := maximal_is_point P M
        obtain ⟨H, monic, degree, norm⟩ := ih (fun N member => maximal N (by simp [member]))
        refine ⟨(X - C u) * H, (monic_X_sub_C u).mul monic, ?_, ?_⟩
        · rw [natDegree_mul (monic_X_sub_C u).ne_zero monic.ne_zero,
            natDegree_X_sub_C, degree]
          simp [Nat.add_comm]
        · rw [Multiset.prod_cons, map_mul, norm]
          change (pointIdeal P u v * (pointIdeal P u v).map (starRingEnd (doubleCover P))) *
            Ideal.span {algebraMap k[X] (doubleCover P) H} = _
          rw [smooth_point_conjugate_pair P u v point (smooth u v point),
            Ideal.span_singleton_mul_span_singleton, map_mul]
  obtain ⟨H, monic, degree, norm⟩ :=
    factors (UniqueFactorizationMonoid.normalizedFactors I) (by
      intro M member
      obtain ⟨prime, divides⟩ := (Ideal.mem_normalizedFactors_iff nonzero).mp member
      exact prime.isMaximal (fun zero =>
        nonzero (le_bot_iff.mp (zero ▸ divides))))
  exact ⟨H, monic, degree, by
    simpa only [Ideal.prod_normalizedFactors_eq_self nonzero] using norm⟩

/-- The degree of the genuine finite zero divisor of a nonzero
regular function equals the degree of its quadratic polynomial norm. -/
theorem smooth_finite_zeros_eq_norm_degree
    {k : Type*} [Field k] [IsAlgClosed k]
    (P : k[X]) [IsDedekindDomain (doubleCover P)]
    (smooth : ∀ u v : k, v ^ 2 = P.eval u →
      P.derivative.eval u ≠ 0 ∨ 2 * v ≠ 0)
    (a : doubleCover P) (nonzero : a ≠ 0) :
    (UniqueFactorizationMonoid.normalizedFactors (Ideal.span {a})).card =
      (QuadraticAlgebra.norm a).natDegree := by
  let I : Ideal (doubleCover P) := Ideal.span {a}
  have nonzeroI : I ≠ ⊥ := by simpa [I] using nonzero
  obtain ⟨H, monic, degree, norm⟩ := ideal_conjugate_norm_degree P smooth I nonzeroI
  have actual :
      affineConjugateNorm P I =
        Ideal.span {algebraMap k[X] (doubleCover P) (QuadraticAlgebra.norm a)} := by
    change Ideal.span {a} * (Ideal.span {a}).map (starRingEnd (doubleCover P)) = _
    rw [Ideal.map_span, Set.image_singleton, Ideal.span_singleton_mul_span_singleton,
      QuadraticAlgebra.algebraMap_norm_eq_mul_star]
    rfl
  have same := actual.symm.trans norm
  have polynomial_divisibility {U V : k[X]}
      (divides : algebraMap k[X] (doubleCover P) U ∣
        algebraMap k[X] (doubleCover P) V) : U ∣ V := by
    obtain ⟨b, relation⟩ := divides
    exact ⟨b.re, by simpa [QuadraticAlgebra.re_mul] using
      congrArg QuadraticAlgebra.re relation⟩
  have forward : H ∣ QuadraticAlgebra.norm a := by
    apply polynomial_divisibility
    apply Ideal.mem_span_singleton.mp
    rw [← same]
    exact Ideal.subset_span rfl
  have backward : QuadraticAlgebra.norm a ∣ H := by
    apply polynomial_divisibility
    apply Ideal.mem_span_singleton.mp
    rw [same]
    exact Ideal.subset_span rfl
  have norm_nonzero : QuadraticAlgebra.norm a ≠ 0 :=
    nonZeroDivisors.ne_zero (QuadraticAlgebra.norm_mem_nonZeroDivisors_iff.mpr
      (mem_nonZeroDivisors_iff_ne_zero.mpr nonzero))
  rw [← degree]
  exact le_antisymm (natDegree_le_of_dvd forward norm_nonzero)
    (natDegree_le_of_dvd backward monic.ne_zero)

#print axioms ideal_conjugate_norm_degree
#print axioms smooth_finite_zeros_eq_norm_degree

end
end BealCM.FiveFibre.ProjectiveCorrespondence
