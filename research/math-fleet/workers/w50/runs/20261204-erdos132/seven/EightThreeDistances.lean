module
public import EightAnchors
public import EightDiameterSplit

public section
namespace Erdos132.DiameterSeparation
open Erdos132.PlanarGram Erdos132.Seven Finset

/-- A set of eight arbitrary sites in the plane cannot have all its
positive squared distances among three prescribed positive values. -/
theorem eight_three_distances_impossible (A : Finset Plane) (hcard : A.card=8)
    {a b D : ℝ} (ha : 0<a) (hab : a<b) (hbD : b<D)
    (distances : ∀ z ∈ A, ∀ w ∈ A, z≠w →
      sqDist z w=a ∨ sqDist z w=b ∨ sqDist z w=D) : False := by
  have bound (z : Plane) (hz : z∈A) (w : Plane) (hw : w∈A) : sqDist z w≤D := by
    by_cases eq : z=w
    · subst w
      simp only [sqDist,dist_self,zero_pow (by decide : (2:ℕ)≠0)]
      linarith
    · rcases distances _ hz _ hw eq with h|h|h <;> linarith
  obtain ⟨q,p,qi,pi,qm,pm,apart,_,avoid⟩ := eight_diameter_split A hcard D bound
  apply four_anchor_eight_impossible q p (a:=a) (x:=b/a) (y:=D/a) ha
    ((one_lt_div ha).mpr hab) ((div_lt_div_iff_of_pos_right ha).mpr hbD) pi
  · intro i j ij
    rw [mul_div_cancel₀ _ ha.ne']
    rcases distances _ (qm i) _ (qm j) (qi.ne ij) with h|h|h
    · exact Or.inl h
    · exact Or.inr h
    · exact ((ne_of_lt (avoid i j ij)) h).elim
  · intro i j
    rw [mul_div_cancel₀ _ ha.ne',mul_div_cancel₀ _ ha.ne']
    exact distances _ (qm j) _ (pm i) (apart j i)
  · intro i j ij
    rw [mul_div_cancel₀ _ ha.ne',mul_div_cancel₀ _ ha.ne']
    exact distances _ (pm i) _ (pm j) (pi.ne ij)

end Erdos132.DiameterSeparation
#print axioms Erdos132.DiameterSeparation.eight_three_distances_impossible
