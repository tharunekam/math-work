import PlanarCoordinatesData
namespace W386Planar

theorem coordinateX26 : ∀ a b : Point, a < b → x 26 a < x 26 b := by decide +kernel

theorem coordinateSigns26 : CoordinateSigns 26 := by
  unfold CoordinateSigns
  decide +kernel

theorem coordinateX27 : ∀ a b : Point, a < b → x 27 a < x 27 b := by decide +kernel

theorem coordinateSigns27 : CoordinateSigns 27 := by
  unfold CoordinateSigns
  decide +kernel

end W386Planar
