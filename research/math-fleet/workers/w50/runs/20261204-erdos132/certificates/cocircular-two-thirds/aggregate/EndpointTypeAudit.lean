import TwoThirdsCircle

open scoped Classical
open OMA.S_erdos_132 (rareDistances)
open Erdos132.CircleIncidence (Plane)

/-- Independent exact type check for a subset contained in the specified circle. -/
example (A B : Finset Plane) (o : Plane) (r : ℝ) (many : 5≤A.card) (sub : B⊆A)
    (positive : 0<r) (circle : ∀ y∈B, dist o y=r) (majority : 2*A.card<3*B.card) :
    2≤(rareDistances A).card :=
  Erdos132.TwoThirdsCircle.two_rare A B o r many sub positive circle majority

/-- Independent exact type check with the occupied circle expressed by its filter. -/
example (A : Finset Plane) (o : Plane) (r : ℝ) (many : 5≤A.card)
    (positive : 0<r) (majority : 2*A.card<3*(A.filter fun y => dist o y=r).card) :
    2≤(rareDistances A).card :=
  Erdos132.TwoThirdsCircle.two_rare_of_circle A o r many positive majority

example {t : ℕ} (positive : 0<t) {w : ℂ} (nonzero : w≠0) (off : ‖w‖≠1)
    (many : t/2≤(Erdos132.OldSpokeCosines.matches t w).card) : t≤51 :=
  Erdos132.TwoThirdsCircle.physical_order positive nonzero off many

#print axioms Erdos132.TwoThirdsCircle.physical_order
#print axioms Erdos132.TwoThirdsCircle.two_rare
#print axioms Erdos132.TwoThirdsCircle.two_rare_of_circle
