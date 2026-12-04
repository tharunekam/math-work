import FiniteFieldPoints
import IntegerCompletion
import RegularIntegers
import TensorPointSeparation

namespace ProfiniteDomain.IntegerCompletion

open OMA.S_mo_361229 ProfiniteDomain.ArithmeticInvariants ProfiniteDomain.Reducedness

/-- The registered question holds for integer source and every finite-type integer target. -/
theorem integer_source_domain_transfer (S : Type) [CommRing S] (fg : Algebra.FiniteType ℤ S)
    (equiv : Nonempty (profCompl ℤ ≃+* profCompl S)) : IsDomain S := by
  let : Algebra.FiniteType ℤ S := fg
  obtain ⟨e⟩ := equiv
  let : IsReduced S := reduced_of_int_source e
  have zero_ne : (0 : S) ≠ 1 := by
    intro h
    have bad := (intCast_eq_iff e 0 1).mpr (by simpa using h)
    exact (by simpa using bad : False)
  let : Nontrivial S := ⟨⟨0, 1, zero_ne⟩⟩
  let : Module.IsTorsionFree ℤ S := Module.IsTorsionFree.of_smul_eq_zero fun n x hx => by
    by_cases hn : n = 0
    · exact Or.inl hn
    · right
      apply charZero_int_mul_injective e n hn
      simpa only [zsmul_eq_mul, mul_zero] using hx
  apply domain_of_unique_finite_points
  intro K _ _
  obtain ⟨g⟩ := finiteFieldPoints_equiv e K
  exact ⟨fun f h => g.symm.injective (Subsingleton.elim _ _)⟩

end ProfiniteDomain.IntegerCompletion
