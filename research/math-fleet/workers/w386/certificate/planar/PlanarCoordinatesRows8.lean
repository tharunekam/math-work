import PlanarCoordinatesData
namespace W386Planar

theorem coordinateX16 : ∀ a b : Point, a < b → x 16 a < x 16 b := by decide +kernel

theorem coordinateSigns16 : CoordinateSigns 16 := by
  unfold CoordinateSigns
  decide +kernel

theorem coordinateX17 : ∀ a b : Point, a < b → x 17 a < x 17 b := by decide +kernel

theorem coordinateSigns17 : CoordinateSigns 17 := by
  unfold CoordinateSigns
  decide +kernel

end W386Planar
