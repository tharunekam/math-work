import PlanarCoordinatesData
namespace W386Planar

theorem coordinateX12 : ∀ a b : Point, a < b → x 12 a < x 12 b := by decide +kernel

theorem coordinateSigns12 : CoordinateSigns 12 := by
  unfold CoordinateSigns
  decide +kernel

theorem coordinateX13 : ∀ a b : Point, a < b → x 13 a < x 13 b := by decide +kernel

theorem coordinateSigns13 : CoordinateSigns 13 := by
  unfold CoordinateSigns
  decide +kernel

end W386Planar
