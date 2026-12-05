import PlanarCoordinatesData
namespace W386Planar

theorem coordinateX24 : ∀ a b : Point, a < b → x 24 a < x 24 b := by decide +kernel

theorem coordinateSigns24 : CoordinateSigns 24 := by
  unfold CoordinateSigns
  decide +kernel

theorem coordinateX25 : ∀ a b : Point, a < b → x 25 a < x 25 b := by decide +kernel

theorem coordinateSigns25 : CoordinateSigns 25 := by
  unfold CoordinateSigns
  decide +kernel

end W386Planar
