import PlanarCoordinatesData
namespace W386Planar

theorem coordinateX32 : ∀ a b : Point, a < b → x 32 a < x 32 b := by decide +kernel

theorem coordinateSigns32 : CoordinateSigns 32 := by
  unfold CoordinateSigns
  decide +kernel

theorem coordinateX33 : ∀ a b : Point, a < b → x 33 a < x 33 b := by decide +kernel

theorem coordinateSigns33 : CoordinateSigns 33 := by
  unfold CoordinateSigns
  decide +kernel

end W386Planar
