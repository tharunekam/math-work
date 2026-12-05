import PlanarCoordinatesData
namespace W386Planar

theorem coordinateX22 : ∀ a b : Point, a < b → x 22 a < x 22 b := by decide +kernel

theorem coordinateSigns22 : CoordinateSigns 22 := by
  unfold CoordinateSigns
  decide +kernel

theorem coordinateX23 : ∀ a b : Point, a < b → x 23 a < x 23 b := by decide +kernel

theorem coordinateSigns23 : CoordinateSigns 23 := by
  unfold CoordinateSigns
  decide +kernel

end W386Planar
