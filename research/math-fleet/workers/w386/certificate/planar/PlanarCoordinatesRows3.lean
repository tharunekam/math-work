import PlanarCoordinatesData
namespace W386Planar

theorem coordinateX6 : ∀ a b : Point, a < b → x 6 a < x 6 b := by decide +kernel

theorem coordinateSigns6 : CoordinateSigns 6 := by
  unfold CoordinateSigns
  decide +kernel

theorem coordinateX7 : ∀ a b : Point, a < b → x 7 a < x 7 b := by decide +kernel

theorem coordinateSigns7 : CoordinateSigns 7 := by
  unfold CoordinateSigns
  decide +kernel

end W386Planar
