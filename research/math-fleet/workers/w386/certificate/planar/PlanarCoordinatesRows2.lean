import PlanarCoordinatesData
namespace W386Planar

theorem coordinateX4 : ∀ a b : Point, a < b → x 4 a < x 4 b := by decide +kernel

theorem coordinateSigns4 : CoordinateSigns 4 := by
  unfold CoordinateSigns
  decide +kernel

theorem coordinateX5 : ∀ a b : Point, a < b → x 5 a < x 5 b := by decide +kernel

theorem coordinateSigns5 : CoordinateSigns 5 := by
  unfold CoordinateSigns
  decide +kernel

end W386Planar
