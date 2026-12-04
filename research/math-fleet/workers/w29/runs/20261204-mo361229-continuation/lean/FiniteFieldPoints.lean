import FiniteTypeDecomposition
import Mathlib.RingTheory.IntegralDomain

namespace ProfiniteDomain.ArithmeticInvariants

open OMA.S_mo_361229 ProfiniteDomain.Decomposition

/-- A homomorphism from a ring to a finite field has a unique closed kernel, and
a homomorphism from that residue field to the target. -/
noncomputable def finiteFieldPointsFromResidues (A K : Type*) [CommRing A] [Field K] [Finite K] :
    ((m : MaximalSpectrum A) × ((A ⧸ m.1) →+* K)) ≃ (A →+* K) := by
  classical
  let assemble : ((m : MaximalSpectrum A) × ((A ⧸ m.1) →+* K)) → (A →+* K) :=
    fun x => x.2.comp (Ideal.Quotient.mk x.1.1)
  have kernel (m : MaximalSpectrum A) (u : (A ⧸ m.1) →+* K) :
      RingHom.ker (assemble ⟨m, u⟩) = m.1 := by
    letI := Ideal.Quotient.field m.1
    exact (RingHom.ker_comp_of_injective _ u.injective).trans Ideal.mk_ker
  apply Equiv.ofBijective assemble
  constructor
  · rintro ⟨m, u⟩ ⟨n, v⟩ h
    have hmn : m = n := MaximalSpectrum.ext
      ((kernel m u).symm.trans ((congrArg RingHom.ker h).trans (kernel n v)))
    subst n
    have huv : u = v := by
      apply RingHom.ext
      intro z
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
      exact DFunLike.congr_fun h x
    cases huv
    rfl
  · intro f
    let : Finite (A ⧸ (RingHom.ker f)) := Finite.of_injective f.kerLift f.kerLift_injective
    let : IsDomain (A ⧸ (RingHom.ker f)) := (Ideal.Quotient.isDomain_iff_prime (RingHom.ker f)).mpr (RingHom.ker_isPrime f)
    let m : MaximalSpectrum A :=
      ⟨(RingHom.ker f), Ideal.Quotient.maximal_of_isField (RingHom.ker f) (Finite.isField_of_domain _)⟩
    refine ⟨⟨m, f.kerLift⟩, ?_⟩
    exact RingHom.ext fun x => f.kerLift_mk x

private def precomposeFieldPoint {A B K : Type*} [CommRing A] [CommRing B] [CommRing K]
    (g : A ≃+* B) : (A →+* K) ≃ (B →+* K) where
  toFun f := f.comp g.symm.toRingHom
  invFun f := f.comp g.toRingHom
  left_inv f := RingHom.ext fun x => by simp
  right_inv f := RingHom.ext fun x => by simp

/-- The registered profinite completion determines the set of points with values
in any given finite field up to bijection. -/
theorem finiteFieldPoints_equiv {R S : Type} [CommRing R] [CommRing S]
    [Algebra.FiniteType ℤ R] [Algebra.FiniteType ℤ S]
    (e : profCompl R ≃+* profCompl S) (K : Type*) [Field K] [Finite K] :
    Nonempty ((R →+* K) ≃ (S →+* K)) := by
  classical
  obtain ⟨σ, hσ⟩ := exists_closedPointMatching e
  let h (m : MaximalSpectrum R) :
      ((R ⧸ m.1) →+* K) ≃ ((S ⧸ (σ m).1) →+* K) :=
    precomposeFieldPoint (Classical.choice (hσ m).2)
  exact ⟨((finiteFieldPointsFromResidues R K).symm.trans (σ.sigmaCongr h)).trans
    (finiteFieldPointsFromResidues S K)⟩

/-- Equality of all finite-field point counts, including every extension degree at
every prime. Both homomorphism sets are finite for these finite-type algebras. -/
theorem finiteFieldPoints_card_eq {R S : Type} [CommRing R] [CommRing S]
    [Algebra.FiniteType ℤ R] [Algebra.FiniteType ℤ S]
    (e : profCompl R ≃+* profCompl S) (K : Type*) [Field K] [Finite K] :
    Nat.card (R →+* K) = Nat.card (S →+* K) := by
  obtain ⟨g⟩ := finiteFieldPoints_equiv e K
  exact Nat.card_congr g

end ProfiniteDomain.ArithmeticInvariants
