import ReflectedColumn
namespace W40NamedColumn
open W40FullPairs W40PairData W40Rules W40Coloring W40Reflection

def verified (i : Nat) (ids : List Nat) : Bool :=
  let e := record i
  match W40FullPairs.parse ((e>>>24).log2+1) (e>>>24) with
  | some (t,1) => W40ReflectedColumn.accepts (cube (left e)) (cube (right e)) ids t
  | _ => false

theorem geometric {i : Nat} {ids : List Nat} (done : verified i ids = true)
    {h : Coloring} (a : Holds h (cube (left (record i)))) (b : Holds (mirror h) (cube (right (record i)))) :
    Target h := by
  unfold verified at done
  dsimp only at done
  split at done
  next t _ => exact W40ReflectedColumn.target done a b
  next => contradiction
end W40NamedColumn
#print axioms W40NamedColumn.geometric
