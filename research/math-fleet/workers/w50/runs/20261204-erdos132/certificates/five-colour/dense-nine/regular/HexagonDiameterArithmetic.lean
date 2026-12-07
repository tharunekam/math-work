module
prelude
public import Init.Data.Int.Lemmas
public import Init.Data.Fin.Lemmas
public import Init.Data.Array.Lemmas
public section
namespace Erdos132.HexagonDiameter

abbrev Point := Int × Int

/-- The centre and the six vertices of a regular hexagon for x²+3y². -/
@[expose] def chart : Array Point :=
  #[(0,0),(2,0),(1,1),(-1,1),(-2,0),(-1,-1),(1,-1)]
@[expose] def loc (i : Fin 7) : Point := chart[i.val]!
@[expose] def norm (u : Point) : Int := u.1^2+3*u.2^2

@[expose] def determinant (u v w : Point) : Int :=
  (2*(v.1-u.1))*(6*(w.2-u.2))-(2*(w.1-u.1))*(6*(v.2-u.2))
@[expose] def xNumerator (u v w : Point) : Int :=
  (norm v-norm u)*(6*(w.2-u.2))-(norm w-norm u)*(6*(v.2-u.2))
@[expose] def yNumerator (u v w : Point) : Int :=
  (2*(v.1-u.1))*(norm w-norm u)-(2*(w.1-u.1))*(norm v-norm u)

@[expose] def test (u v w : Point) : Int :=
  let d := determinant u v w
  (xNumerator u v w-d*u.1)^2+3*(yNumerator u v w-d*u.2)^2-16*d^2

theorem all_triples : ∀ i j k : Fin 7, i≠j → i≠k → j≠k →
    test (loc i) (loc j) (loc k) ≠ 0 := by decide +kernel

end Erdos132.HexagonDiameter
#print axioms Erdos132.HexagonDiameter.all_triples
