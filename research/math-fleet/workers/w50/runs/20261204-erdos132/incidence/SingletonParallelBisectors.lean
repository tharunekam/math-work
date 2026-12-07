import SingletonCircleCubes

namespace Erdos132.ParallelBisectors
open Erdos132.CircleCubes (XY dSq)

def reflect (h : ℝ) (p : XY) : XY := (p.1,2*h-p.2)

/-- After a common translation and rotation, the two proposed bisectors have
heights 0 and H. Each foreign fixed anchor on the opposite line forces the same
nonzero change. The distance between the two movers then changes twice as much. -/
theorem double_change (H dx : ℝ) (p q : XY) (a b : ℝ)
    (p_change : dSq (reflect 0 p) (a,H)-dSq p (a,H)=dx)
    (q_change : dSq (reflect H q) (b,0)-dSq q (b,0)=dx) :
    dSq (reflect 0 p) (reflect H q)-dSq p q=2*dx := by
  unfold reflect dSq at *
  dsimp only at *
  linear_combination p_change + q_change

theorem excluded (H dx : ℝ) (p q : XY) (a b : ℝ) (nz : dx≠0)
    (p_change : dSq (reflect 0 p) (a,H)-dSq p (a,H)=dx)
    (q_change : dSq (reflect H q) (b,0)-dSq q (b,0)=dx)
    (palette : dSq (reflect 0 p) (reflect H q)-dSq p q=0 ∨
      dSq (reflect 0 p) (reflect H q)-dSq p q=dx) : False := by
  have eq := double_change H dx p q a b p_change q_change
  rcases palette with h|h <;> apply nz <;> linarith

end Erdos132.ParallelBisectors

#print axioms Erdos132.ParallelBisectors.double_change
#print axioms Erdos132.ParallelBisectors.excluded
