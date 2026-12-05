import PlanarCoordinatesData
namespace W386Planar

theorem coordinateX30 : ∀ a b : Point, a < b → x 30 a < x 30 b := by decide +kernel

theorem coordinateSigns30 : CoordinateSigns 30 := by
  unfold CoordinateSigns
  decide +kernel

theorem coordinateX31 : ∀ a b : Point, a < b → x 31 a < x 31 b := by decide +kernel

theorem coordinateSigns31 : CoordinateSigns 31 := by
  unfold CoordinateSigns
  decide +kernel

end W386Planar
