import AllCharacteristics
import FiniteFieldPoints
import TensorPointSeparation

namespace ProfiniteDomain.IntegerCompletion

/-- A ring contained in the rationals admits at most one homomorphism to any
commutative ring. The reduced denominator of every element is already a unit. -/
theorem subsingleton_ringHom_of_rat_embedding {R A : Type*} [CommRing R] [CommRing A]
    (ι : R →+* ℚ) (hinj : Function.Injective ι) : Subsingleton (R →+* A) := by
  constructor
  intro f g
  ext x
  let q := ι x
  have relation : x * (q.den : R) = (q.num : R) := by
    apply hinj
    simpa only [map_mul, map_natCast, map_intCast] using Rat.mul_den_eq_num q
  have image (h : R →+* A) : h x * (q.den : A) = (q.num : A) := by
    simpa only [map_mul, map_natCast, map_intCast] using congrArg h relation
  have coprime : IsCoprime (q.num : A) (q.den : A) := by
    simpa using q.isCoprime_num_den.map (Int.castRingHom A)
  have unit : IsUnit (q.den : A) := coprime.symm.isUnit_of_dvd
    ⟨f x, by rw [mul_comm, image f]⟩
  exact unit.mul_right_cancel ((image f).trans (image g).symm)

end ProfiniteDomain.IntegerCompletion

namespace ProfiniteDomain.IntegerCompletion

open OMA.S_mo_361229 ProfiniteDomain.ArithmeticInvariants ProfiniteDomain.Reducedness

/-- Domain transfer for every finite-type integer algebra that embeds in the rationals. -/
theorem rational_source_domain_transfer (R S : Type) [CommRing R] [CommRing S]
    [Algebra.FiniteType ℤ R] [Algebra.FiniteType ℤ S]
    (ι : R →+* ℚ) (hinj : Function.Injective ι)
    (e : profCompl R ≃+* profCompl S) : IsDomain S := by
  letI : IsDomain R := hinj.isDomain ι
  letI : CharZero R := ⟨fun m n h => Nat.cast_injective (R := ℚ)
    (by simpa only [map_natCast] using congrArg ι h)⟩
  letI : IsReduced S := reduced_of_exact_completion_equiv e
  have h01 : (0 : S) ≠ 1 := by
    intro h
    have hR := (intCast_eq_iff e 0 1).mpr (by simpa using h)
    simpa using hR
  letI : Nontrivial S := ⟨⟨0, 1, h01⟩⟩
  letI : Module.IsTorsionFree ℤ S := Module.IsTorsionFree.of_smul_eq_zero fun n x hx => by
    by_cases hn : n = 0
    · exact Or.inl hn
    · right
      apply charZero_int_mul_injective e n hn
      simpa only [zsmul_eq_mul, mul_zero] using hx
  apply domain_of_unique_finite_points
  intro K _ _
  obtain ⟨g⟩ := finiteFieldPoints_equiv e K
  exact ⟨fun f h => g.symm.injective ((subsingleton_ringHom_of_rat_embedding ι hinj).elim _ _)⟩

end ProfiniteDomain.IntegerCompletion
