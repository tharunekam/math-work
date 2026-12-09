import ResidualInertia
import Mathlib.RepresentationTheory.Invariants

namespace BealCM

section General
variable {R G V W : Type*} [CommRing R] [Group G] [Fintype G]
variable [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]

/-- Averaging commutes with an intertwiner. In particular any invariant vector of
an equivariant quotient lifts to a genuinely invariant vector upstairs. -/
theorem equivariant_fixed_vector_lift (ρ : Representation R G V) (σ : Representation R G W)
    (π : V →ₗ[R] W) (commutes : ∀ g v, π (ρ g v) = σ g (π v))
    (onto : Function.Surjective π) (hcard : IsUnit (Fintype.card G : R)) :
    ∀ w ∈ σ.invariants, ∃ v ∈ ρ.invariants, π v=w := by
  classical
  letI : Invertible (Fintype.card G:R) := hcard.invertible
  intro w hw
  obtain ⟨v,hv⟩ := onto w
  refine ⟨ρ.averageMap v,ρ.averageMap_invariant v,?_⟩
  have natural : π (ρ.averageMap v)=σ.averageMap (π v) := by
    simp [Representation.averageMap,GroupAlgebra.average,map_sum,commutes]
  rw [natural,hv,σ.averageMap_id w hw]

/-- If multiplication by d on the lattice is injective, d-divisibility of an
invariant vector already holds inside the fixed module. -/
theorem invariant_saturated (d : R) (cancel : Function.Injective (fun v : V => d • v))
    (ρ : Representation R G V) {v : V} (hv : v ∈ ρ.invariants) :
    (∃ w : V, d • w=v) ↔ ∃ w ∈ ρ.invariants, d • w=v := by
  constructor
  · rintro ⟨w,hw⟩
    refine ⟨w,?_,hw⟩
    intro g
    apply cancel
    rw [← (ρ g).map_smul,hw]
    exact hv g
  · rintro ⟨w,_,hw⟩
    exact ⟨w,hw⟩

/-- The fixed part of an arbitrary stable quotient is the reduction of the
fixed part of the integral representation whenever the group order is invertible. -/
theorem quotient_fixed_lift (ρ : Representation R G V) (U : Submodule R V)
    (stable : ∀ g, U ≤ U.comap (ρ g)) (hcard : IsUnit (Fintype.card G : R)) :
    ∀ x ∈ (ρ.quotient U stable).invariants, ∃ v ∈ ρ.invariants, U.mkQ v=x := by
  apply equivariant_fixed_vector_lift ρ (ρ.quotient U stable) U.mkQ
  · intro g v
    rfl
  · exact U.mkQ_surjective
  · exact hcard
end General

/-- For p≥113, every stable quotient of the p-adic lattice carries exactly the
reductions of the fixed vectors for a local inertia group whose order divides twenty.
This applies to the full group and to each ramification subgroup independently. -/
theorem registered_inertia_fixed_lift {p : ℕ} [Fact (Nat.Prime p)] {G V : Type*}
    [Group G] [Fintype G] [AddCommGroup V] [Module ℤ_[p] V]
    (hp : 113≤p) (hord : Fintype.card G∣20)
    (ρ : Representation ℤ_[p] G V) (U : Submodule ℤ_[p] V)
    (stable : ∀ g, U ≤ U.comap (ρ g)) :
    ∀ x ∈ (ρ.quotient U stable).invariants, ∃ v ∈ ρ.invariants, U.mkQ v=x := by
  apply quotient_fixed_lift ρ U stable
  by_contra h
  obtain ⟨w,hw⟩ := (PadicInt.norm_lt_one_iff_dvd (Fintype.card G : ℤ_[p])).mp
    (PadicInt.not_isUnit_iff.mp h)
  have hh : (Fintype.card G : ZMod p)=0 := by
    have hr := congrArg (PadicInt.toZMod (p := p)) hw
    simpa only [map_natCast,map_mul,ZMod.natCast_self,zero_mul] using hr
  have hle := Nat.le_of_dvd (by decide : 0<20)
    ((ZMod.natCast_eq_zero_iff (Fintype.card G) p).mp hh |>.trans hord)
  omega

#print axioms equivariant_fixed_vector_lift
#print axioms invariant_saturated
#print axioms registered_inertia_fixed_lift
end BealCM
