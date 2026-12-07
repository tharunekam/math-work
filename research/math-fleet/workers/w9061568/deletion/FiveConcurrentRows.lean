import ProjectiveChart

namespace FourPointLines.ProjectiveChart
open Lean.Grind

private theorem same_components {K : Type u} {p q : Triple K}
    (hx : p.x = q.x) (hy : p.y = q.y) (hz : p.z = q.z) : p = q := by
  cases p
  cases q
  cases hx
  cases hy
  cases hz
  rfl

private theorem cyclic_incidence [CommRing K] (a b c : Triple K) :
    determinant a b c = evaluate c (cross a b) := by
  dsimp [determinant, evaluate, cross]
  grind

private theorem adjacent_intersections [CommRing K] (a b c : Triple K) :
    cross (cross a b) (cross b c) = scale (determinant a b c) b := by
  apply same_components <;> dsimp [cross, scale, determinant, evaluate] <;> grind

private theorem scale_zero_if_incident [CommRing K] (l p q : Triple K)
    (h : cross p q = origin) (hon : evaluate l q = 0) :
    scale (evaluate l p) q = origin := by
  have hx := congrArg (fun v : Triple K => v.x) h
  have hy := congrArg (fun v : Triple K => v.y) h
  have hz := congrArg (fun v : Triple K => v.z) h
  dsimp [cross, origin] at hx hy hz
  dsimp [evaluate] at hon
  apply same_components <;> dsimp [scale, evaluate, origin] <;> grind

theorem incident_of_same_projective_point [Field K] (l p q : Triple K)
    (nonzero : q ≠ origin) (same : cross p q = origin)
    (hq : evaluate l q = 0) : evaluate l p = 0 := by
  apply Classical.byContradiction
  intro h
  have hi := Field.inv_mul_cancel h
  have zero := scale_zero_if_incident l p q same hq
  have hx := congrArg (fun v : Triple K => v.x) zero
  have hy := congrArg (fun v : Triple K => v.y) zero
  have hz := congrArg (fun v : Triple K => v.z) zero
  dsimp [scale, origin] at hx hy hz
  apply nonzero
  apply same_components <;> dsimp [origin] <;> grind

/-- Three overlapping concurrent triples of five projective lines have one
common projective point whenever the two shared pairs have nonzero joins. -/
theorem five_rows_concurrent [Field K] (r₀ r₁ r₂ r₃ r₄ : Triple K)
    (h₁₂ : cross r₁ r₂ ≠ origin) (h₂₃ : cross r₂ r₃ ≠ origin)
    (h₀ : determinant r₀ r₁ r₂ = 0) (h₁ : determinant r₁ r₂ r₃ = 0)
    (h₂ : determinant r₂ r₃ r₄ = 0) :
    ∃ p : Triple K, p ≠ origin ∧ evaluate r₀ p = 0 ∧
      evaluate r₁ p = 0 ∧ evaluate r₂ p = 0 ∧
      evaluate r₃ p = 0 ∧ evaluate r₄ p = 0 := by
  have same : cross (cross r₁ r₂) (cross r₂ r₃) = origin := by
    rw [adjacent_intersections, h₁]
    apply same_components <;> dsimp [scale, origin] <;> grind
  have h₃ := (cyclic_incidence r₁ r₂ r₃).symm.trans h₁
  have h₄ := (cyclic_incidence r₂ r₃ r₄).symm.trans h₂
  exact ⟨cross r₁ r₂, h₁₂, h₀, (mark_incident r₁ r₂).1,
    (mark_incident r₁ r₂).2, h₃,
    incident_of_same_projective_point r₄ _ _ h₂₃ same h₄⟩

end FourPointLines.ProjectiveChart
