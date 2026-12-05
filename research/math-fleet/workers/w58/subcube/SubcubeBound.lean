import SubcubeCount
import SubcubeFiber

open scoped BigOperators symmDiff

namespace MathFleet.W58.Subcube

variable {I : Type*} [DecidableEq I] [Fintype I]

private def translate (b : Finset I) : Equiv.Perm (Finset I) where
  toFun y := y ∆ b
  invFun y := y ∆ b
  left_inv y := by
    ext i
    simp only [Finset.mem_symmDiff]
    tauto
  right_inv y := by
    ext i
    simp only [Finset.mem_symmDiff]
    tauto

private theorem families (r : I → Row I) (y : Finset I) :
    SubcubeCount.fiber (active r) translate y = fiber r y := by
  classical
  ext b
  simp [SubcubeCount.fiber, translate, fiber]

/-- The exponential degree moment of every square-free subcube-row graph. -/
theorem subcube_moment (r : I → Row I) (hs : SquareFree r) :
    (∑ x : Finset I, 2 ^ (active r x).card) ≤
      Fintype.card (Finset I) * (Fintype.card I + 1) := by
  apply SubcubeCount.exponential_moment (active r) translate
  intro y i j hij
  rw [families]
  exact fiber_not_shatters_pair r hs y hij

/-- With 2^h ≤ n+1 < 2^(h+1), this is the sharp upper bound on the
sum of all vertex degrees. Keeping the result integral avoids division. -/
theorem subcube_degree_sum (r : I → Row I) (hs : SquareFree r)
    (h k : ℕ) (hk : Fintype.card I + 1 = 2^h + k) :
    2^h * (∑ x : Finset I, (active r x).card) ≤
      Fintype.card (Finset I) * (2^h * h + k) := by
  apply SubcubeCount.degree_sum (active r) translate _ h k hk
  intro y i j hij
  rw [families]
  exact fiber_not_shatters_pair r hs y hij

#print axioms subcube_moment
#print axioms subcube_degree_sum

end MathFleet.W58.Subcube
