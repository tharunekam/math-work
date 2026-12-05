import PlanarCoordinatesData
namespace W386Planar

theorem coordinateX8 : ∀ a b : Point, a < b → x 8 a < x 8 b := by decide +kernel

theorem coordinateSigns8 : CoordinateSigns 8 := by
  unfold CoordinateSigns
  decide +kernel

theorem coordinateX9 : ∀ a b : Point, a < b → x 9 a < x 9 b := by decide +kernel

theorem coordinateSigns9 : CoordinateSigns 9 := by
  unfold CoordinateSigns
  decide +kernel

end W386Planar
