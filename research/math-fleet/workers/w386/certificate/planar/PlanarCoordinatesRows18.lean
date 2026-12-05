import PlanarCoordinatesData
namespace W386Planar

theorem coordinateX36 : ∀ a b : Point, a < b → x 36 a < x 36 b := by decide +kernel

theorem coordinateSigns36 : CoordinateSigns 36 := by
  unfold CoordinateSigns
  decide +kernel

theorem coordinateX37 : ∀ a b : Point, a < b → x 37 a < x 37 b := by decide +kernel

theorem coordinateSigns37 : CoordinateSigns 37 := by
  unfold CoordinateSigns
  decide +kernel

end W386Planar
