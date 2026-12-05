import PlanarCoordinatesData
namespace W386Planar

theorem coordinateX38 : ∀ a b : Point, a < b → x 38 a < x 38 b := by decide +kernel

theorem coordinateSigns38 : CoordinateSigns 38 := by
  unfold CoordinateSigns
  decide +kernel

theorem coordinateX39 : ∀ a b : Point, a < b → x 39 a < x 39 b := by decide +kernel

theorem coordinateSigns39 : CoordinateSigns 39 := by
  unfold CoordinateSigns
  decide +kernel

end W386Planar
