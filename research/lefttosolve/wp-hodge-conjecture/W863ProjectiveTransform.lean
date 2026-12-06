import W863FrameAction
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-! Invariance of the registered polynomial equations and hyperplane avoidance
under an arbitrary invertible change of homogeneous coordinates. -/
namespace W863ProjectiveTransform

open OMA.S_wp_hodge_conjecture W863LinearPlanes W863FrameAction W863FlagGeometry
open scoped BigOperators

variable {n : ℕ}

abbrev Poly (n : ℕ) := MvPolynomial (Fin (n+1)) ℂ

noncomputable def coordinate (A : Module.End ℂ (Coordinates n)) (i : Fin (n+1)) : Poly n :=
  equation ((LinearMap.proj i).comp A)

theorem eval_coordinate (A : Module.End ℂ (Coordinates n)) (z : Coordinates n) (i : Fin (n+1)) :
    MvPolynomial.eval z (coordinate A i) = A z i := eval_equation _ _

noncomputable def substitute (A : Module.End ℂ (Coordinates n)) (p : Poly n) : Poly n :=
  MvPolynomial.aeval (coordinate A) p

theorem substitute_homogeneous (A : Module.End ℂ (Coordinates n)) {p : Poly n} {d : ℕ}
    (h : p.IsHomogeneous d) : (substitute A p).IsHomogeneous d := by
  simpa only [substitute, one_mul] using
    h.aeval (coordinate A) (fun i => equation_homogeneous ((LinearMap.proj i).comp A))

theorem eval_substitute (A : Module.End ℂ (Coordinates n)) (p : Poly n) (z : Coordinates n) :
    MvPolynomial.eval z (substitute A p) = MvPolynomial.eval (A z) p := by
  change MvPolynomial.aeval z (MvPolynomial.aeval (coordinate A) p) = MvPolynomial.aeval (A z) p
  rw [MvPolynomial.comp_aeval_apply]
  have eqn : (fun i => MvPolynomial.aeval z (coordinate A i)) = A z :=
    funext (eval_coordinate A z)
  rw [eqn]

/-- Literal set of rank-one projectors in the transformed homogeneous coordinates. -/
def image (e : Coordinates n ≃ₗ[ℂ] Coordinates n) (Y : Set (HSpace n)) : Set (HSpace n) :=
  {x | ∃ z : Coordinates n, z ≠ 0 ∧ projPt z ∈ Y ∧ projPt (e z) = x}

private theorem nz (e : Coordinates n ≃ₗ[ℂ] Coordinates n) {z : Coordinates n} (h : z ≠ 0) :
    e z ≠ 0 := fun he => h (e.injective (he.trans e.map_zero.symm))

private theorem projective_congr (e : Coordinates n ≃ₗ[ℂ] Coordinates n) {z w : Coordinates n}
    (hz : z ≠ 0) (hw : w ≠ 0) (eqn : projPt z = projPt w) : projPt (e z) = projPt (e w) := by
  let x : Full n := ⟨projPt z, ⟨z, by trivial, hz, rfl⟩⟩
  exact (act_repr e x z hz rfl).symm.trans (act_repr e x w hw eqn.symm)

theorem mem_image_projPt (e : Coordinates n ≃ₗ[ℂ] Coordinates n) (Y : Set (HSpace n))
    {z : Coordinates n} (hz : z ≠ 0) : projPt z ∈ image e Y ↔ projPt (e.symm z) ∈ Y := by
  constructor
  · rintro ⟨w, hw, hy, eqn⟩
    have he := projective_congr e.symm (nz e hw) hz eqn
    rw [e.symm_apply_apply] at he
    exact he ▸ hy
  · intro hy
    exact ⟨e.symm z, nz e.symm hz, hy, congrArg projPt (e.apply_symm_apply z)⟩

theorem image_eq_act (e : Coordinates n ≃ₗ[ℂ] Coordinates n) (Y : Set (HSpace n)) :
    image e Y = (fun x : Full n => (act e x).val) '' {x : Full n | x.val ∈ Y} := by
  ext p
  constructor
  · rintro ⟨z, hz, hy, eqn⟩
    let x : Full n := ⟨projPt z, ⟨z, by trivial, hz, rfl⟩⟩
    exact ⟨x, hy, (act_repr e x z hz rfl).trans eqn⟩
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨z, _, hz, he⟩ := x.property
    exact ⟨z, hz, he.symm ▸ hx, (act_repr e x z hz he).symm⟩

theorem image_mono (e : Coordinates n ≃ₗ[ℂ] Coordinates n) {Y Z : Set (HSpace n)}
    (h : Y ⊆ Z) : image e Y ⊆ image e Z := by
  rintro x ⟨z, hz, hy, eqn⟩
  exact ⟨z, hz, h hy, eqn⟩

/-- Use the inverse substitution on all defining homogeneous equations. -/
theorem projAlg_image (e : Coordinates n ≃ₗ[ℂ] Coordinates n) {Y : Set (HSpace n)}
    (hY : ProjAlg n Y) : ProjAlg n (image e Y) := by
  obtain ⟨P, homogeneous, locus⟩ := hY
  refine ⟨(substitute e.symm.toLinearMap) '' P, ?_, ?_⟩
  · rintro _ ⟨p, hp, rfl⟩
    obtain ⟨d, hd⟩ := homogeneous p hp
    exact ⟨d, substitute_homogeneous _ hd⟩
  · intro x
    constructor
    · rintro ⟨z, hz, hy, eqn⟩
      obtain ⟨w, hw, same, vanishes⟩ := (locus _).mp hy
      refine ⟨e w, nz e hw, (projective_congr e hw hz same).trans eqn, ?_⟩
      rintro _ ⟨p, hp, rfl⟩
      calc
        _ = MvPolynomial.eval (e.symm (e w)) p := eval_substitute _ _ _
        _ = MvPolynomial.eval w p := congrArg (fun a => MvPolynomial.eval a p) (e.symm_apply_apply w)
        _ = 0 := vanishes p hp
    · rintro ⟨z, hz, eqn, vanishes⟩
      refine ⟨e.symm z, nz e.symm hz, (locus _).mpr ⟨e.symm z, nz e.symm hz, rfl, ?_⟩,
        (congrArg projPt (e.apply_symm_apply z)).trans eqn⟩
      intro p hp
      exact (eval_substitute e.symm.toLinearMap p z).symm.trans (vanishes _ ⟨p, hp, rfl⟩)

private noncomputable def row (v : Coordinates n) : Module.Dual ℂ (Coordinates n) :=
  ∑ i, v i • LinearMap.proj i

private theorem row_apply (v z : Coordinates n) : row v z = ∑ i, v i * z i := by
  simp only [row, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul]

/-- The k+1 avoiding covectors also pull back through the inverse matrix. -/
theorem smallSupport_image (e : Coordinates n ≃ₗ[ℂ] Coordinates n) {Y : Set (HSpace n)}
    {k : ℕ} (hY : SmallSupport n k Y) : SmallSupport n k (image e Y) := by
  obtain ⟨L, avoid⟩ := hY.2
  let Q (j : Fin (k+1)) := (row (L j)).comp e.symm.toLinearMap
  refine ⟨projAlg_image e hY.1, (fun j i => Q j (Pi.single i 1)), ?_⟩
  intro z hz hy
  obtain ⟨j, hj⟩ := avoid _ (nz e.symm hz) ((mem_image_projPt e Y hz).mp hy)
  refine ⟨j, ?_⟩
  rw [linear_expansion (Q j) z]
  change row (L j) (e.symm z) ≠ 0
  rw [row_apply]
  exact hj

end W863ProjectiveTransform
