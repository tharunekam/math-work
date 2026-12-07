import Std

namespace SquarePyramidal8782

theorem diagonalPoint : (49953 : Int)^3 + (-27934 : Int)^3 = 299856261311 * 7^3 := by
  decide +kernel

theorem noSurfaceRootModFive :
    ∀ t : Fin 5, (t.val^3 + 5 - t.val) % 5 ≠ 210768 % 5 := by
  decide +kernel

theorem noTorsionRootModFive :
    ∀ w : Fin 5, (w.val^3 + 3*w.val + 3) % 5 ≠ 0 := by
  decide +kernel

end SquarePyramidal8782

#print axioms SquarePyramidal8782.diagonalPoint
#print axioms SquarePyramidal8782.noSurfaceRootModFive
#print axioms SquarePyramidal8782.noTorsionRootModFive
