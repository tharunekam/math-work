import ParityWitness
import SharpH2

namespace W241Bounds

open W40Coloring OrderedRun

/-- A six-point set satisfying every upstream four-point parity condition,
with the improved span attached to its actual monochromatic chain shape. -/
theorem sharp_H2_hexagon (h : Coloring) (packet : Packet h)
    (noTrue : ∀ xs : List Point, xs.length = 5 → ¬ OrderedMonochromatic h true xs)
    (noFalse : ∀ xs : List Point, xs.length = 6 → ¬ OrderedMonochromatic h false xs)
    (a : h 6 7 8 = true) (b : h 7 8 9 = false)
    (c : h 6 7 9 = true) (d : h 6 8 9 = true) (e : h 3 4 5 = false)
    (f : h 10 11 12 = true) (g : h 7 9 10 = false) :
    (Joined h 4 4 11 ∧ BoundedEvenSet h 6 11) ∨
    (Joined h 5 3 12 ∧ BoundedEvenSet h 6 12) :=
  even_six_of_joined packet (sharp_joined_chains h packet noTrue noFalse a b c d e f g)

#print axioms sharp_H2_hexagon

end W241Bounds
