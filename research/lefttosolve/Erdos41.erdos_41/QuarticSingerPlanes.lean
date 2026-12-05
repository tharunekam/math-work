module
prelude
public import QuarticSingerCoset

@[expose] public section
namespace Erdos41.QuarticSingerPlanes
open Lean.Grind Erdos41.QuarticSingerCoset
variable {K : Type} [Field K]

/-- The homogeneous quadratic with roots σt and σ³t, weighted by k,
plus its conjugate, has fixed coefficients and takes value (center t)k
at t. This gives every point of the quadratic coset in the plane. -/
theorem coset_in_plane {σ : Cycle K} (t : K) {k : K} (kq : Quadratic σ k) :
    Plane σ t (center σ t*k) := by
  change σ.map (σ.map k)=k at kq
  refine ⟨k+σ.map k,
    0-(k*(σ.map t+μ σ t)+σ.map k*(t+τ σ t)),
    k*σ.map t*μ σ t+σ.map k*t*τ σ t,?_,?_,?_,?_⟩
  · unfold Fixed
    rw [σ.add,kq]
    grind only
  · unfold Fixed τ μ
    simp only [σ.sub,σ.zero,σ.add,σ.mul,σ.fourth,kq,τ]
    grind only
  · unfold Fixed τ μ
    simp only [σ.add,σ.mul,σ.fourth,kq,τ]
    grind only
  · unfold center
    grind only

theorem quadratic_shift_planes_iff {σ : Cycle K} {t α z : K} (tq : ¬Quadratic σ t)
    (aq : Quadratic σ α) (an : ¬Fixed σ α) :
    (Plane σ t z ∧ Plane σ t (α*z)) ↔ ∃ k, Quadratic σ k ∧ z=center σ t*k := by
  constructor
  · rintro ⟨pz,pa⟩
    exact quadratic_shift_coset tq aq an pz pa
  · rintro ⟨k,kq,rfl⟩
    have akq : Quadratic σ (α*k) := by
      change σ.map (σ.map α)=α at aq
      change σ.map (σ.map k)=k at kq
      unfold Quadratic τ
      simp only [σ.mul,aq,kq]
    constructor
    · exact coset_in_plane t kq
    · have p := coset_in_plane t akq
      have h : α*(center σ t*k)=center σ t*(α*k) := by grind only
      rwa [h]

end Erdos41.QuarticSingerPlanes
#print axioms Erdos41.QuarticSingerPlanes.coset_in_plane
#print axioms Erdos41.QuarticSingerPlanes.quadratic_shift_planes_iff
