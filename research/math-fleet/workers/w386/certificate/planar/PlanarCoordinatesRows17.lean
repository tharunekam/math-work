import PlanarCoordinatesData
namespace W386Planar

theorem coordinateX34 : ∀ a b : Point, a < b → x 34 a < x 34 b := by decide +kernel

theorem coordinateSigns34 : CoordinateSigns 34 := by
  unfold CoordinateSigns
  decide +kernel

theorem coordinateX35 : ∀ a b : Point, a < b → x 35 a < x 35 b := by decide +kernel

theorem coordinateSigns35 : CoordinateSigns 35 := by
  unfold CoordinateSigns
  decide +kernel

end W386Planar
