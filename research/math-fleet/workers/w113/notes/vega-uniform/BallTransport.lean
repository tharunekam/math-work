import AnchorRadius
import Mathlib.Tactic.NormNum

open scoped BigOperators
namespace VegaFourBall

/-- Upgrade the radius-1/13, ordered-1/26 bound to the radius-2/25,
ordered-1/25 bound. A fixed convex combination suffices for every input radius. -/
theorem extend_inner_ball {V : Type*} [Fintype V] (A : V → V → Prop) [DecidableRel A]
    (u w : V → ℝ) (hu : ∀ i, 0 ≤ u i) (hw : ∀ i, 0 ≤ w i)
    (hu1 : ∑ i, u i = 1) (hw1 : ∑ i, w i = 1)
    (hd : (∑ i, |w i-u i|) ≤ 2/25)
    (inside : ∀ v : V → ℝ, (∀ i, 0 ≤ v i) → (∑ i, v i)=1 →
      (∑ i, |v i-u i|) ≤ 1/13 →
      ∃ s : V → ℝ, (∀ i, 0≤s i ∧ s i≤v i) ∧ (∑ i,s i)=1/2 ∧
        VegaTransport.form A s s ≤ 1/26) :
    ∃ t : V → ℝ, (∀ i, 0≤t i ∧ t i≤w i) ∧ (∑ i,t i)=1/2 ∧
        VegaTransport.form A t t ≤ 1/25 := by
  let v (i : V) := (1/26 : ℝ)*u i+(25/26 : ℝ)*w i
  have v0 (i : V) : 0 ≤ v i := by dsimp [v]; linarith [hu i,hw i]
  have v1 : (∑ i,v i)=1 := by
    simp only [v,Finset.sum_add_distrib,← Finset.mul_sum,hu1,hw1]
    norm_num
  have vu (i : V) : |v i-u i|=(25/26 : ℝ)*|w i-u i| := by
    have h : v i-u i = (25/26 : ℝ)*(w i-u i) := by dsimp [v]; ring
    rw [h,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<25/26)]
  have vw (i : V) : |v i-w i|=(1/26 : ℝ)*|w i-u i| := by
    have h : v i-w i = -((1/26 : ℝ)*(w i-u i)) := by dsimp [v]; ring
    rw [h,abs_neg,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<1/26)]
  have hinner : (∑ i, |v i-u i|) ≤ 1/13 := by simp_rw [vu, ← Finset.mul_sum]; linarith
  have houter : (∑ i, |v i-w i|) ≤ 1/325 := by simp_rw [vw, ← Finset.mul_sum]; linarith
  obtain ⟨s,hs,hm,he⟩ := inside v v0 v1 hinner
  obtain ⟨t,ht,htm,hte⟩ := VegaTransport.transfer A s w (fun i => (hs i).1) hw hm hw1
  have hl := VegaTransport.deficit_le_half_l1 v w s (fun i => (hs i).2) v1 hw1
  exact ⟨t,ht,htm,by linarith⟩

end VegaFourBall
#print axioms VegaFourBall.extend_inner_ball
