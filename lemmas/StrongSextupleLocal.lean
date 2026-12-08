import Init

namespace SquareAdditiveSearch.StrongSextupleLocal

/-- The quadratic residues modulo 53, including zero. -/
def square53 (n : Nat) : Bool :=
  [0,1,4,6,7,9,10,11,13,15,16,17,24,25,28,29,36,37,38,40,42,43,44,46,47,49,52].contains (n % 53)

theorem allSquaresIncluded (u : Fin 53) : square53 (u.val * u.val) = true := by
  revert u
  decide

def fourthPair (k : Fin 6) : List Nat × List Nat :=
  match k.val with
  | 0 => ([16,52],[37,0])
  | 1 => ([16,37],[52,0])
  | 2 => ([16,0],[52,37])
  | 3 => ([52,37],[16,0])
  | 4 => ([52,0],[16,37])
  | _ => ([37,0],[16,52])

/-- If four rational linear factors divided by d are squares, their products
with d and all pair products must be squares modulo 53. The latter tests
also constrain the projective endpoints, where d vanishes modulo 53. -/
def squareProducts (d : Nat) (factors : List Nat) : Bool :=
  factors.all (fun z => square53 (d*z)) &&
  factors.all (fun z => factors.all (fun w => square53 (z*w)))

def admissible (partition : Fin 6) (m n : Nat) : Bool :=
  let extra := fourthPair partition
  let left := [39,50] ++ extra.1
  let right := [39,50] ++ extra.2
  squareProducts m (left.map (fun c => (m + (53 - c*n%53))%53)) &&
  squareProducts n (right.map (fun c => (n+c*m)%53))

/-- Every projective point in P¹(F₅₃), in all six ordered assignments of the
four remaining sextuple elements, violates a necessary square condition. -/
theorem noNormalizedPole (partition : Fin 6) (point : Fin 54) :
    admissible partition (if point.val < 53 then point.val else 1)
      (if point.val < 53 then 1 else 0) = false := by
  revert partition point
  decide

end SquareAdditiveSearch.StrongSextupleLocal
