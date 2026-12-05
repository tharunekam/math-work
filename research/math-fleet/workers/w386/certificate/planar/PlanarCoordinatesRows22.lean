import PlanarCoordinatesData
namespace W386Planar

theorem coordinateX44 : ∀ a b : Point, a < b → x 44 a < x 44 b := by decide +kernel

theorem coordinateSigns44 : CoordinateSigns 44 := by
  unfold CoordinateSigns
  decide +kernel

theorem coordinateX45 : ∀ a b : Point, a < b → x 45 a < x 45 b := by decide +kernel

theorem coordinateSigns45 : CoordinateSigns 45 := by
  unfold CoordinateSigns
  decide +kernel

end W386Planar
