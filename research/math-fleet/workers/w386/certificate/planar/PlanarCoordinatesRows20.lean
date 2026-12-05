import PlanarCoordinatesData
namespace W386Planar

theorem coordinateX40 : ∀ a b : Point, a < b → x 40 a < x 40 b := by decide +kernel

theorem coordinateSigns40 : CoordinateSigns 40 := by
  unfold CoordinateSigns
  decide +kernel

theorem coordinateX41 : ∀ a b : Point, a < b → x 41 a < x 41 b := by decide +kernel

theorem coordinateSigns41 : CoordinateSigns 41 := by
  unfold CoordinateSigns
  decide +kernel

end W386Planar
