import W863CarrierRounding

/-! Face naturality of affine carrier rounding, even when labels repeat. -/
namespace W863CarrierNaturality

open W863RipsRealization

variable {ι : Type*} [Fintype ι]

/-- Restricting a singular simplex along an arbitrary vertex map commutes
with affine rounding. No injectivity of the vertex map or selector is needed. -/
theorem rounding_natural {j k : ℕ} (a : Fin (j+1) → Fin (k+1))
    (q : Point ι → ι) (s : Point (Fin (k+1)) → Point ι)
    (x : Point (Fin (j+1))) :
    _root_.stdSimplex.map
      (fun v => q (s (_root_.stdSimplex.map a (_root_.stdSimplex.vertex v)))) x =
    _root_.stdSimplex.map
      (fun v => q (s (_root_.stdSimplex.vertex v))) (_root_.stdSimplex.map a x) := by
  classical
  rw [_root_.stdSimplex.map_comp_apply]
  simp [Function.comp_def]

end W863CarrierNaturality
