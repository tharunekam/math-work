import UniformPointBound
import Mathlib.RingTheory.NoetherNormalization

namespace ProfiniteDomain.PointBounds

/-- A finite map to affine n-space supplies a single constant controlling point
counts over every finite extension field of the base. -/
theorem finite_polynomial_map_bound {k A : Type*} [Field k] [CommRing A] [Algebra k A]
    (d : ℕ) (g : MvPolynomial (Fin d) k →ₐ[k] A) (hg : g.Finite) :
    ∃ m : ℕ, ∀ (K : Type) [Field K] [Algebra k K] [Finite K],
      Nat.card (A →ₐ[k] K) ≤ m * Nat.card K ^ d := by
  classical
  let B := MvPolynomial (Fin d) k
  letI : Algebra B A := g.toRingHom.toAlgebra
  let : Module.Finite B A := hg
  obtain ⟨m, t, ht⟩ := Module.Finite.exists_fin (R := B) (M := A)
  refine ⟨m, ?_⟩
  intro K _ _ _
  letI := Fintype.ofFinite K
  let r : (A →ₐ[k] K) → (Fin d → K) := fun f i => f (g (MvPolynomial.X i))
  let fiber (v : Fin d → K) := {f : A →ₐ[k] K // r f = v}
  have hfiber (v : Fin d → K) : Finite (fiber v) ∧ Nat.card (fiber v) ≤ m := by
    let p : B →ₐ[k] K := MvPolynomial.aeval v
    letI : Algebra B K := p.toRingHom.toAlgebra
    let lift : fiber v → (A →ₐ[B] K) := fun x =>
      { x.1.toRingHom with
        commutes' := fun b => by
          have he : x.1.comp g = p := MvPolynomial.algHom_ext fun i => by
            simpa [p, r] using congrFun x.2 i
          exact DFunLike.congr_fun he b }
    have hinj : Function.Injective lift := by
      intro x y h
      exact Subtype.ext (AlgHom.ext fun a => DFunLike.congr_fun h a)
    let : Finite (A →ₐ[B] K) := (independent_restrictions (K := K) t ht).finite
    exact ⟨Finite.of_injective lift hinj,
      (Nat.card_le_card_of_injective lift hinj).trans (pointFiber_card_le (K := K) t ht)⟩
  let (v : Fin d → K) : Finite (fiber v) := (hfiber v).1
  calc
    Nat.card (A →ₐ[k] K) = Nat.card ((v : Fin d → K) × fiber v) :=
      Nat.card_congr (Equiv.sigmaFiberEquiv r).symm
    _ = ∑ v : Fin d → K, Nat.card (fiber v) := Nat.card_sigma
    _ ≤ ∑ _v : Fin d → K, m := Finset.sum_le_sum fun v _ => (hfiber v).2
    _ = m * Nat.card K ^ d := by simp [Nat.card_eq_fintype_card, Nat.mul_comm]

/-- The Noether normalization dimension and an extension-independent upper-bound
constant exist for every nonzero finite-type algebra over a field. -/
theorem finite_type_point_bound (k A : Type*) [Field k] [CommRing A] [Nontrivial A]
    [Algebra k A] [Algebra.FiniteType k A] :
    ∃ (d m : ℕ) (g : MvPolynomial (Fin d) k →ₐ[k] A), Function.Injective g ∧ g.Finite ∧
      ∀ (K : Type) [Field K] [Algebra k K] [Finite K],
      Nat.card (A →ₐ[k] K) ≤ m * Nat.card K ^ d := by
  obtain ⟨d, g, hg, hfinite⟩ := exists_finite_inj_algHom_of_fg k A
  obtain ⟨m, hm⟩ := finite_polynomial_map_bound d g hfinite
  exact ⟨d, m, g, hg, hfinite, hm⟩

end ProfiniteDomain.PointBounds
