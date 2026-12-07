import CircleFourMeasurementFibre
import CircleRankCuts
import Mathlib.Analysis.SpecialFunctions.Complex.CircleMap
import Mathlib.Topology.Order.IntermediateValue

namespace Erdos132.CircleFourMeasurements
open Finset
open scoped Classical

/-- Each edge whose measured distances strictly straddle a threshold
contains a circle point at that distance. Interior witnesses from
distinct angular edges are distinct, even across an unwrapped period. -/
theorem crossed_intervals {α : Type*} (E : Finset α) (l h : α→ℝ) (a r : ℝ) (rp : 0<r)
    (limits : ∀e∈E,a≤l e ∧ l e<h e ∧ h e≤a+2*Real.pi)
    (separated : ∀e∈E,∀g∈E,e≠g → h e≤l g ∨ h g≤l e) (p : ℂ) (away : p≠0) (c : ℝ) :
    let f := fun t => dist (circleMap 0 r t) p
    (E.filter (fun e => (f (l e)<c ∧ c<f (h e)) ∨ (f (h e)<c ∧ c<f (l e)))).card≤2 := by
  classical
  let f (t : ℝ) := dist (circleMap 0 r t) p
  let V := E.filter (fun e => (f (l e)<c ∧ c<f (h e)) ∨ (f (h e)<c ∧ c<f (l e)))
  change V.card≤2
  have continuous : Continuous f := by dsimp [f,circleMap];fun_prop
  have exists_point (i : {e // e∈V}) : ∃t∈Set.Ioo (l i.val) (h i.val),f t=c := by
    obtain ⟨inside,side⟩ := mem_filter.mp i.property
    have order := (limits _ inside).2.1.le
    rcases side with up|down
    · exact intermediate_value_Ioo order continuous.continuousOn up
    · exact intermediate_value_Ioo' order continuous.continuousOn down
  let t (i : {e // e∈V}) := (exists_point i).choose
  have spec (i : {e // e∈V}) : (l i.val<t i ∧ t i<h i.val) ∧ f (t i)=c :=
    (exists_point i).choose_spec
  let z (i : {e // e∈V}) := circleMap 0 r (t i)
  have interval (i : {e // e∈V}) : t i∈Set.Ico a (a+2*Real.pi) := by
    obtain ⟨lo,_,hi⟩ := limits i.val (mem_filter.mp i.property).1
    exact ⟨lo.trans (spec i).1.1.le,(spec i).1.2.trans_le hi⟩
  have inject : Function.Injective z := by
    intro i j same
    have eq := injOn_circleMap_of_abs_sub_le' (c:=(0:ℂ)) rp.ne'
      (show a+2*Real.pi-a≤2*Real.pi by linarith) (interval i) (interval j) same
    apply Subtype.ext
    by_contra ne
    rcases separated i.val (mem_filter.mp i.property).1 j.val (mem_filter.mp j.property).1 ne with ij|ji
    · linarith only [eq,(spec i).1.2,(spec j).1.1,ij]
    · linarith only [eq,(spec j).1.2,(spec i).1.1,ji]
  have bound := two_ranges (V.attach.image z) 0 p (Ne.symm away) r c (by
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact ⟨by simp [z,dist_zero_right,norm_circleMap_zero,abs_of_pos rp],(spec i).2⟩)
  simpa only [card_image_of_injective _ inject,card_attach] using bound

/-- The total rank variation on disjoint edges of one turn of the
actual Euclidean circle. The palette may contain distances unused by
the individual observer. -/
theorem circle_rank_variation {α : Type*} (E : Finset α) (l h : α→ℝ) (a r : ℝ) (rp : 0<r)
    (limits : ∀e∈E,a≤l e ∧ l e<h e ∧ h e≤a+2*Real.pi)
    (separated : ∀e∈E,∀g∈E,e≠g → h e≤l g ∨ h g≤l e) (p : ℂ) (away : p≠0)
    {k : ℕ} (labels : Fin k ↪o ℝ) (before after : α→Fin k)
    (row : ∀e∈E,dist (circleMap 0 r (l e)) p=labels (before e) ∧
      dist (circleMap 0 r (h e)) p=labels (after e)) :
    (∑e∈E,jump (before e).val (after e).val)≤2*(k-1) := by
  classical
  apply variation_of_cuts E k _ _ (fun e _ => (before e).isLt) (fun e _ => (after e).isLt)
  intro j hj
  let u : Fin k := ⟨j,by omega⟩
  let v : Fin k := ⟨j+1,by omega⟩
  have ordered : u<v := by change j<j+1;omega
  let c := (labels u+labels v)/2
  have lo : labels u<c := by dsimp [c]; linarith only [labels.strictMono ordered]
  have hi : c<labels v := by dsimp [c]; linarith only [labels.strictMono ordered]
  apply le_trans _ (crossed_intervals E l h a r rp limits separated p away c)
  apply card_le_card
  intro e he
  obtain ⟨inside,cross⟩ := mem_filter.mp he
  obtain ⟨minle,ltmax⟩ := mem_Ico.mp cross
  apply mem_filter.mpr
  refine ⟨inside,?_⟩
  change (dist (circleMap 0 r (l e)) p<c ∧ c<dist (circleMap 0 r (h e)) p) ∨
    (dist (circleMap 0 r (h e)) p<c ∧ c<dist (circleMap 0 r (l e)) p)
  rw [(row e inside).1,(row e inside).2]
  rcases le_total (before e).val (after e).val with le|ge
  · rw [min_eq_left le] at minle
    rw [max_eq_right le] at ltmax
    exact Or.inl ⟨(labels.monotone (show before e≤u from minle)).trans_lt lo,
      hi.trans_le (labels.monotone (show v≤after e from Nat.succ_le_of_lt ltmax))⟩
  · rw [min_eq_right ge] at minle
    rw [max_eq_left ge] at ltmax
    exact Or.inr ⟨(labels.monotone (show after e≤u from minle)).trans_lt lo,
      hi.trans_le (labels.monotone (show v≤before e from Nat.succ_le_of_lt ltmax))⟩

end Erdos132.CircleFourMeasurements
#print axioms Erdos132.CircleFourMeasurements.crossed_intervals
#print axioms Erdos132.CircleFourMeasurements.circle_rank_variation
