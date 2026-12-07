import CircleFourRankGeometry
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

namespace Erdos132.CircleFourMeasurements
open Finset
open scoped Classical

/-- Angular endpoints of the complete cycle of any finite set on a
positive-radius circle. The final endpoint is unwrapped by one turn. -/
structure CircleCycle (B : Finset ℂ) (r : ℝ) where
  a : ℝ
  l : ℂ→ℝ
  h : ℂ→ℝ
  limits : ∀e∈B,a≤l e ∧ l e<h e ∧ h e≤a+2*Real.pi
  separated : ∀e∈B,∀g∈B,e≠g → h e≤l g ∨ h g≤l e
  start : ∀e∈B,circleMap 0 r (l e)=e
  follows : ∀e∈B,circleMap 0 r (h e)∈B ∧ circleMap 0 r (h e)≠e

private theorem reconstruct_arg (r : ℝ) (z : ℂ) (hr : ‖z‖=r) :
    circleMap 0 r z.arg=z := by
  apply Complex.ext
  · rw [circleMap_zero_re,←hr,Complex.norm_mul_cos_arg]
  · rw [circleMap_zero_im,←hr,Complex.norm_mul_sin_arg]

noncomputable def full_cycle (B : Finset ℂ) (r : ℝ) (circle : ∀b∈B,‖b‖=r) (many : 2≤B.card) :
    CircleCycle B r := by
  classical
  let T := B.image Complex.arg
  have polar (b : ℂ) (hb : b∈B) := reconstruct_arg r b (circle b hb)
  have inj : (↑B : Set ℂ).InjOn Complex.arg := by
    intro b hb c hc eq
    exact (polar b hb).symm.trans ((congrArg (circleMap 0 r) eq).trans (polar c hc))
  have size : T.card=B.card := card_image_of_injOn inj
  have nonempty : T.Nonempty := card_pos.mp (by omega)
  let a := T.min' nonempty
  let after (x : ℝ) := T.filter (fun y => x<y)
  let next (x : ℝ) := if w : (after x).Nonempty then (after x).min' w else a+2*Real.pi
  have amin : a∈T := min'_mem _ _
  have lower (x : ℝ) (hx : x∈T) : a≤x := min'_le _ _ hx
  have wraps (x : ℝ) (hx : x∈T) : x<a+2*Real.pi := by
    obtain ⟨z,_,ez⟩ := mem_image.mp hx
    obtain ⟨w,_,ew⟩ := mem_image.mp amin
    linarith only [Complex.arg_le_pi z,Complex.neg_pi_lt_arg w,ez,ew]
  have adjacent (x : ℝ) (w : (after x).Nonempty) : next x∈T ∧ x<next x := by
    simp only [next,dif_pos w]
    exact mem_filter.mp (min'_mem _ _)
  have next_le (x y : ℝ) (hy : y∈T) (xy : x<y) : next x≤y := by
    have mem : y∈after x := mem_filter.mpr ⟨hy,xy⟩
    have w : (after x).Nonempty := ⟨y,mem⟩
    simp only [next,dif_pos w]
    exact min'_le _ _ mem
  have same {x : ℝ} (hx : x∈T) (empty : ¬(after x).Nonempty) : x≠a := by
    intro eq
    have fixed (y : ℝ) (hy : y∈T) : y=x := by
      apply le_antisymm
      · exact le_of_not_gt (fun h => empty ⟨y,mem_filter.mpr ⟨hy,h⟩⟩)
      · simpa only [eq] using lower y hy
    obtain ⟨p,hp,q,hq,pq⟩ := one_lt_card.mp (show 1<T.card by omega)
    exact pq ((fixed p hp).trans (fixed q hq).symm)
  refine ⟨a,Complex.arg,(fun z => next z.arg),?_,?_,polar,?_⟩
  · intro z hz
    have mem : z.arg∈T := mem_image_of_mem _ hz
    refine ⟨lower _ mem,?_⟩
    by_cases w : (after z.arg).Nonempty
    · exact ⟨(adjacent _ w).2,(wraps _ (adjacent _ w).1).le⟩
    · simp only [next,dif_neg w]
      exact ⟨wraps _ mem,le_rfl⟩
  · intro y hy z hz ne
    rcases lt_or_gt_of_ne (fun eq => ne (inj hy hz eq)) with yz|zy
    · exact Or.inl (next_le _ _ (mem_image_of_mem _ hz) yz)
    · exact Or.inr (next_le _ _ (mem_image_of_mem _ hy) zy)
  · intro z hz
    have mem : z.arg∈T := mem_image_of_mem _ hz
    by_cases w : (after z.arg).Nonempty
    · obtain ⟨inT,greater⟩ := adjacent _ w
      obtain ⟨b,hb,eq⟩ := mem_image.mp inT
      rw [←eq,polar b hb]
      exact ⟨hb,fun same => (ne_of_lt greater) ((congrArg Complex.arg same).symm.trans eq)⟩
    · obtain ⟨b,hb,eq⟩ := mem_image.mp amin
      rw [show next z.arg=a+2*Real.pi by simp [next,w],periodic_circleMap 0 r a,←eq,polar b hb]
      exact ⟨hb,fun beq => same mem w ((congrArg Complex.arg beq).symm.trans eq)⟩

end Erdos132.CircleFourMeasurements
#print axioms Erdos132.CircleFourMeasurements.full_cycle
