import PlanarCoordinatesData
namespace W386Planar

theorem coordinateX42 : ∀ a b : Point, a < b → x 42 a < x 42 b := by decide +kernel

theorem coordinateSigns42 : CoordinateSigns 42 := by
  unfold CoordinateSigns
  decide +kernel

theorem coordinateX43 : ∀ a b : Point, a < b → x 43 a < x 43 b := by decide +kernel

theorem coordinateSigns43 : CoordinateSigns 43 := by
  unfold CoordinateSigns
  decide +kernel

end W386Planar
