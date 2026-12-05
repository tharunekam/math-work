import PlanarCoordinatesData
namespace W386Planar

theorem coordinateX18 : ∀ a b : Point, a < b → x 18 a < x 18 b := by decide +kernel

theorem coordinateSigns18 : CoordinateSigns 18 := by
  unfold CoordinateSigns
  decide +kernel

theorem coordinateX19 : ∀ a b : Point, a < b → x 19 a < x 19 b := by decide +kernel

theorem coordinateSigns19 : CoordinateSigns 19 := by
  unfold CoordinateSigns
  decide +kernel

end W386Planar
