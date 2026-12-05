import PlanarCoordinatesData
namespace W386Planar

theorem coordinateX28 : ∀ a b : Point, a < b → x 28 a < x 28 b := by decide +kernel

theorem coordinateSigns28 : CoordinateSigns 28 := by
  unfold CoordinateSigns
  decide +kernel

theorem coordinateX29 : ∀ a b : Point, a < b → x 29 a < x 29 b := by decide +kernel

theorem coordinateSigns29 : CoordinateSigns 29 := by
  unfold CoordinateSigns
  decide +kernel

end W386Planar
