import DirectInput

namespace W40FastGeometry
open W40Coloring W40Atoms W40Rules W40Dense W40Bridge

private def pairCheck (t : Fin 12) : Bool :=
  (List.finRange 16).all fun a => (List.finRange 16).all fun b => decide (a < b →
    forward (denseIndex (.inr (t,a,b))) = encode (.inr (t,a,b)))
private theorem pair1 : pairCheck 1 = true := by decide +kernel
private theorem pair2 : pairCheck 2 = true := by decide +kernel
private theorem pair3 : pairCheck 3 = true := by decide +kernel
private theorem pair4 : pairCheck 4 = true := by decide +kernel

private theorem pairElim (t : Fin 12) (ht : pairCheck t = true) (a b : Fin 16) (hab : a < b) :
    forward (denseIndex (.inr (t,a,b))) = encode (.inr (t,a,b)) := by
  have h1 := List.all_eq_true.mp ht a (List.mem_finRange _)
  have h2 := List.all_eq_true.mp h1 b (List.mem_finRange _)
  exact (of_decide_eq_true h2) hab
theorem pairInverse (t : Fin 12) (a b : Fin 16) (hab : a < b)
    (ht : t.val = 1 ∨ t.val = 2 ∨ t.val = 3 ∨ t.val = 4) :
    forward (denseIndex (.inr (t,a,b))) = encode (.inr (t,a,b)) := by
  rcases ht with h | h | h | h
  · obtain rfl : t = 1 := Fin.ext h
    exact pairElim 1 pair1 a b hab
  · obtain rfl : t = 2 := Fin.ext h
    exact pairElim 2 pair2 a b hab
  · obtain rfl : t = 3 := Fin.ext h
    exact pairElim 3 pair3 a b hab
  · obtain rfl : t = 4 := Fin.ext h
    exact pairElim 4 pair4 a b hab

end W40FastGeometry
#print axioms W40FastGeometry.pairInverse
