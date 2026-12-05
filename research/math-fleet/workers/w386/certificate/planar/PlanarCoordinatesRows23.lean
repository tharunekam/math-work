import PlanarCoordinatesData
namespace W386Planar

theorem coordinateX46 : ∀ a b : Point, a < b → x 46 a < x 46 b := by decide +kernel

theorem coordinateSigns46 : CoordinateSigns 46 := by
  unfold CoordinateSigns
  decide +kernel

theorem coordinateX47 : ∀ a b : Point, a < b → x 47 a < x 47 b := by decide +kernel

theorem coordinateSigns47 : CoordinateSigns 47 := by
  unfold CoordinateSigns
  decide +kernel

end W386Planar
