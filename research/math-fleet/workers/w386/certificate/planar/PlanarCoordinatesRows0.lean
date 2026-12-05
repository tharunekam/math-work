import PlanarCoordinatesData
namespace W386Planar

theorem coordinateX0 : ∀ a b : Point, a < b → x 0 a < x 0 b := by decide +kernel

theorem coordinateSigns0 : CoordinateSigns 0 := by
  unfold CoordinateSigns
  decide +kernel

theorem coordinateX1 : ∀ a b : Point, a < b → x 1 a < x 1 b := by decide +kernel

theorem coordinateSigns1 : CoordinateSigns 1 := by
  unfold CoordinateSigns
  decide +kernel

end W386Planar
