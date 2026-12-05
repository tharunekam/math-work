import PlanarCoordinatesData
namespace W386Planar

theorem coordinateX2 : ∀ a b : Point, a < b → x 2 a < x 2 b := by decide +kernel

theorem coordinateSigns2 : CoordinateSigns 2 := by
  unfold CoordinateSigns
  decide +kernel

theorem coordinateX3 : ∀ a b : Point, a < b → x 3 a < x 3 b := by decide +kernel

theorem coordinateSigns3 : CoordinateSigns 3 := by
  unfold CoordinateSigns
  decide +kernel

end W386Planar
