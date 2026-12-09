import ResidualFixedLattice
import Mathlib.LinearAlgebra.Isomorphisms

namespace BealCM

variable {R G V : Type*} [CommRing R] [Group G] [Fintype G] [AddCommGroup V] [Module R V]

/-- The submodule of scalar multiples of a given element d of the coefficient ring. -/
def scalarMultiples (d : R) (V : Type*) [AddCommGroup V] [Module R V] : Submodule R V :=
  LinearMap.range (d • (LinearMap.id : V →ₗ[R] V))

private theorem scalarMultiples_iff (d : R) (v : V) :
    v ∈ scalarMultiples d V ↔ ∃ w : V, d • w=v := Iff.rfl

theorem scalarMultiples_stable (d : R) (ρ : Representation R G V) (g : G) :
    scalarMultiples d V ≤ (scalarMultiples d V).comap (ρ g) := by
  intro v hv
  obtain ⟨w,hw⟩ := (scalarMultiples_iff d v).1 hv
  change (ρ g) v ∈ scalarMultiples d V
  exact (scalarMultiples_iff d _).2 ⟨(ρ g) w, by rw [← hw,map_smul]⟩

/-- Exact base change of fixed vectors modulo a non-zero-divisor on the lattice.
Both sides carry their original R-linear structure. The equivalence comes from
the restriction of the quotient map. -/
noncomputable def fixedResidueEquiv (d : R) (ρ : Representation R G V)
    (cancel : Function.Injective (fun v : V => d • v))
    (hcard : IsUnit (Fintype.card G:R)) :
    (ρ.invariants ⧸ scalarMultiples d ρ.invariants) ≃ₗ[R]
      (ρ.quotient (scalarMultiples d V) (scalarMultiples_stable d ρ)).invariants := by
  let U := scalarMultiples d V
  let σ := ρ.quotient U (scalarMultiples_stable d ρ)
  let f : ρ.invariants →ₗ[R] σ.invariants :=
    (U.mkQ.comp ρ.invariants.subtype).codRestrict σ.invariants (fun v g => by
      change U.mkQ (ρ g v.val) = U.mkQ v.val
      rw [v.property g])
  have surj : Function.Surjective f := by
    intro w
    obtain ⟨v,hv,he⟩ := quotient_fixed_lift ρ U (scalarMultiples_stable d ρ) hcard w.val w.property
    exact ⟨⟨v,hv⟩,Subtype.ext he⟩
  have ker_eq : LinearMap.ker f = scalarMultiples d ρ.invariants := by
    ext x
    have hzero : f x=0 ↔ x.val∈U := by
      constructor
      · intro h
        have hh := congrArg Subtype.val h
        change U.mkQ x.val=0 at hh
        have hk : x.val ∈ LinearMap.ker U.mkQ := hh
        rwa [Submodule.ker_mkQ] at hk
      · intro h
        apply Subtype.ext
        change U.mkQ x.val=0
        change x.val∈LinearMap.ker U.mkQ
        rwa [Submodule.ker_mkQ]
    rw [LinearMap.mem_ker,hzero]
    change (x.val∈scalarMultiples d V) ↔ x∈scalarMultiples d ρ.invariants
    rw [scalarMultiples_iff,scalarMultiples_iff,invariant_saturated d cancel ρ x.property]
    constructor
    · rintro ⟨v,hv,he⟩
      exact ⟨⟨v,hv⟩,Subtype.ext he⟩
    · rintro ⟨v,he⟩
      exact ⟨v.val,v.property,congrArg Subtype.val he⟩
  exact (Submodule.quotEquivOfEq _ _ ker_eq.symm).trans (f.quotKerEquivOfSurjective surj)

#print axioms fixedResidueEquiv
end BealCM
