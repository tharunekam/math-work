import PlanarCoordinatesData
namespace W386Planar

theorem coordinateX20 : ∀ a b : Point, a < b → x 20 a < x 20 b := by decide +kernel

theorem coordinateSigns20 : CoordinateSigns 20 := by
  unfold CoordinateSigns
  decide +kernel

theorem coordinateX21 : ∀ a b : Point, a < b → x 21 a < x 21 b := by decide +kernel

theorem coordinateSigns21 : CoordinateSigns 21 := by
  unfold CoordinateSigns
  decide +kernel

end W386Planar
