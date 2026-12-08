import PhysicalObserverDiameterSoundness
import PhysicalObserverRowSoundness

namespace Erdos132.ObserverPatterns
open Erdos132.RoundedInterval
open Erdos132.ObserverInterval (PointBox Represents stride brackets)
open Erdos132.ObserverCharts (Point dist2)

theorem good_frame (M : Model) (t : Triple) (h : t∈(frame M).good) :
    t.1<7 ∧ t.2.1<7 ∧ t.2.2<7 ∧ ObserverInterval.outsideZero
      (ObserverInterval.det stride (atPoint (frame M) t.1) (atPoint (frame M) t.2.1)
        (atPoint (frame M) t.2.2))=true := by
  obtain ⟨mem,good⟩:=List.mem_filter.mp h
  have facts : triples.all (fun z=>decide (z.1<7 ∧ z.2.1<7 ∧ z.2.2<7))=true := by decide
  obtain ⟨i,j,k⟩:t.1<7 ∧ t.2.1<7 ∧ t.2.2<7 := of_decide_eq_true (List.all_eq_true.mp facts t mem)
  refine ⟨i,j,k,?_⟩
  simpa only [atPoint,frame,map_vertices _ _ i,map_vertices _ _ j,map_vertices _ _ k] using good

theorem pair_limits (q : Nat × Nat) (h : q∈pairs) : q.1<7 ∧ q.2<7 := by
  have ok : pairs.all (fun z=>decide (z.1<7 ∧ z.2<7))=true := by decide
  exact of_decide_eq_true (List.all_eq_true.mp ok q h)

theorem bounds_fold {D : Int} {r : ℝ} (xs : List Box) (base : Box) (initial : Rep D base r)
    (fits : ∀ b∈xs,Rep D b r) : Rep D (xs.foldl brackets base) r := by
  induction xs generalizing base with
  | nil => exact initial
  | cons x xs ih =>
    exact ih _ (ObserverInterval.brackets_rep initial (fits x (.head _))) (fun b h=>fits b (.tail _ h))

theorem palette_actual (M : Model) (grade : seedCharts M=true) (p : Nat → Point) (r : Nat → ℝ)
    (coords : ∀ i,i<7 → Represents stride (site M i) (p i))
    (edges : ∀ e∈pairs,dist2 (p e.1) (p e.2)=r (pairHue M e))
    (c : Nat) (hc : c<5) : Rep stride (palette M c) (r c) := by
  have gg:=grade
  simp only [seedCharts,Bool.and_eq_true_iff] at gg
  obtain ⟨⟨⟨⟨⟨⟨_,pairG⟩,colorG⟩,_⟩,_⟩,_⟩,_⟩:=gg
  let xs:=(pairs.filter (fun t=>pairHue M t==c)).map (pairRadius M)
  have every (b : Box) (hb : b∈xs) : Rep stride b (r c) := by
    obtain ⟨e,me,eq⟩:=List.mem_map.mp hb
    obtain ⟨mem,col⟩:=List.mem_filter.mp me
    have ec : pairHue M e=c := by simpa using col
    obtain ⟨i,j⟩:=pair_limits e mem
    have go := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp pairG e mem)).1
    have value:=ObserverInterval.metric_rep (by decide : 0<stride) (coords _ i) (coords _ j) go
    rw [edges e mem,ec] at value
    exact eq ▸ value
  change Rep stride (allBounds xs) (r c)
  cases he : xs with
  | nil =>
    have ok := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp colorG c (List.mem_range.mpr hc))).1
    change (allBounds xs).ok=true at ok
    simp [he,allBounds] at ok
  | cons a as =>
    apply bounds_fold as a
    · exact every a (by rw [he]; exact .head _)
    · intro b hb
      exact every b (by rw [he]; exact .tail _ hb)

theorem max_fold_ge (f : Box → Int) (xs : List Box) (z : Int) :
    z≤xs.foldl (fun t x=>max t (f x)) z := by
  induction xs generalizing z with
  | nil => exact le_rfl
  | cons a as ih => exact (le_max_left _ _).trans (ih _)

theorem max_fold_member (f : Box → Int) (xs : List Box) (z : Int) (b : Box) (h : b∈xs) :
    f b≤xs.foldl (fun t x=>max t (f x)) z := by
  induction xs generalizing z with
  | nil => simp at h
  | cons a as ih =>
    rcases List.mem_cons.mp h with eq|mem
    · subst b
      exact (le_max_right _ _).trans (max_fold_ge f as _)
    · exact ih _ mem

theorem max_fold_bound (f : Box → Int) (xs : List Box) (z : Int) (R : ℝ)
    (hz : (z:ℝ)≤R) (each : ∀ b∈xs,(f b:ℝ)≤R) :
    ((xs.foldl (fun t x=>max t (f x)) z : Int):ℝ)≤R := by
  induction xs generalizing z with
  | nil => exact hz
  | cons a as ih =>
    apply ih
    · by_cases le : z≤f a
      · rw [max_eq_right le]
        exact each a (.head _)
      · rw [max_eq_left (le_of_not_ge le)]
        exact hz
    · intro b hb
      exact each b (.tail _ hb)

end Erdos132.ObserverPatterns
#print axioms Erdos132.ObserverPatterns.good_frame
#print axioms Erdos132.ObserverPatterns.palette_actual
