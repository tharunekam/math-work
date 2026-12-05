import PlanarCoordinatesData
namespace W386Planar

theorem coordinateX14 : ∀ a b : Point, a < b → x 14 a < x 14 b := by decide +kernel

theorem coordinateSigns14 : CoordinateSigns 14 := by
  unfold CoordinateSigns
  decide +kernel

theorem coordinateX15 : ∀ a b : Point, a < b → x 15 a < x 15 b := by decide +kernel

theorem coordinateSigns15 : CoordinateSigns 15 := by
  unfold CoordinateSigns
  decide +kernel

end W386Planar
