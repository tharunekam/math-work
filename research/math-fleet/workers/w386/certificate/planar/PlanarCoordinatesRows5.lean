import PlanarCoordinatesData
namespace W386Planar

theorem coordinateX10 : ∀ a b : Point, a < b → x 10 a < x 10 b := by decide +kernel

theorem coordinateSigns10 : CoordinateSigns 10 := by
  unfold CoordinateSigns
  decide +kernel

theorem coordinateX11 : ∀ a b : Point, a < b → x 11 a < x 11 b := by decide +kernel

theorem coordinateSigns11 : CoordinateSigns 11 := by
  unfold CoordinateSigns
  decide +kernel

end W386Planar
