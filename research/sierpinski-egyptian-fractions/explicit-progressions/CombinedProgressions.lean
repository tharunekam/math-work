import Residue17
import QuadraticMajorityCover

/-! Combine the 16 linear lifts with the independent quadratic residue sets. -/
namespace SierpinskiProgressions

theorem covered (p : ℕ) (hb : p%16380=1)
    (eligible : p%17≠1 ∨ ∃ (k : ℕ) (g : SierpinskiMajority.Group) (a : ℕ × ℕ),
      p=278460*k+1 ∧ g∈SierpinskiMajority.groups ∧ a∈g.roots ∧ p≡a.1 [MOD g.q]) :
    SierpinskiQuadraticDivisor.Solution p := by
  rcases eligible with h | ⟨k,g,a,he,hg,ha,hm⟩
  · exact SierpinskiResidue17.cover p hb h
  · subst p
    exact SierpinskiMajority.cover hg ha hm

/-- At most the uncovered quadratic classes in a single lift mod 17 remain. -/
theorem strict_thirtythree_of_thirtyfour :
    34*SierpinskiMajority.products.2 < 17*SierpinskiMajority.products.1 := by
  have h := SierpinskiMajority.majority_and_counts.1
  omega

end SierpinskiProgressions
