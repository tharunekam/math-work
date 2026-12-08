import PhysicalObserverExtensionCore
import PhysicalObserverCoverage

namespace Erdos132.ObserverPatterns
open Erdos132.RoundedInterval
open Erdos132.ObserverInterval (stride Represents brackets metric)
open Erdos132.ObserverCharts (Point dist2)

private theorem shared_radius_fold (ds : List Box) (word : Nat) (R : ℝ) (is : List Nat) (start : Box)
    (h0 : Rep stride start R) (each : ∀ i∈is,spoke word i=5 → Rep stride (ds.getD i zero) R) :
    Rep stride (is.foldl (fun d i=>if spoke word i=5 then brackets d (ds.getD i zero) else d) start) R := by
  induction is generalizing start with
  | nil => exact h0
  | cons i is ih =>
    apply ih
    · by_cases f : spoke word i=5
      · exact (by simpa [f] using ObserverInterval.brackets_rep h0 (each i (.head _) f))
      · simpa [f] using h0
    · intro j hj
      exact each j (.tail _ hj)

theorem selected_observer_enclosed (M : Model) (e : Entry) (p : Nat → Point) (w : Point)
    (r : Nat → ℝ) (coord : ∀ i,i<7 → Represents stride (site M i) (p i))
    (palette : ∀ k,k<6 → Rep stride (radius (frame M) k) (r k))
    (sizes : ∀ i,i<7 → spoke e.word i<6) (edge : ∀ i,i<7 → dist2 w (p i)=r (spoke e.word i))
    (valid : (makeObserver (frame M) e).valid=true) :
    Represents stride (makeObserver (frame M) e).pos w ∧ Rep stride (makeObserver (frame M) e).rad (r 5) := by
  let F:=frame M
  let S:=e.seed
  let z:=seedPoint F S
  let ds:=vertices.map (fun i=>metric stride z (atPoint F i))
  change (((seedAgrees F e && z.1.ok && z.2.ok) && ds.all (fun b=>b.ok)) && _)=true at valid
  obtain ⟨before,_⟩:=Bool.and_eq_true_iff.mp valid
  obtain ⟨pOK,allOK⟩:=Bool.and_eq_true_iff.mp before
  obtain ⟨left,yOK⟩:=Bool.and_eq_true_iff.mp pOK
  obtain ⟨agree,xOK⟩:=Bool.and_eq_true_iff.mp left
  obtain ⟨bound,which⟩:=Bool.and_eq_true_iff.mp agree
  obtain ⟨ins,fixedC⟩:=Bool.and_eq_true_iff.mp bound
  have good : S.indices∈F.good := of_decide_eq_true ins
  obtain ⟨a,b,d,away⟩:=good_frame M S.indices good
  obtain ⟨ij,k⟩:=Bool.and_eq_true_iff.mp fixedC
  obtain ⟨i,j⟩:=Bool.and_eq_true_iff.mp ij
  have ag (l : Nat) (hl : l<7) : Represents stride (atPoint F l) (p l) := by
    simpa only [F,atPoint,frame,map_vertices _ _ hl] using coord l hl
  have selection : S.common=true → S.colors=(5,5,5) := by
    intro eq
    have branch : decide (S.colors=(5,5,5))=true := by simpa only [eq,if_true] using which
    exact of_decide_eq_true branch
  have real : Represents stride z w :=
    seed_point_rep F S p w (spoke e.word) r ag palette sizes edge a b d
      (by simpa using i) (by simpa using j) (by simpa using k) selection away
      (Bool.and_eq_true_iff.mpr ⟨xOK,yOK⟩)
  refine ⟨real,?_⟩
  apply shared_radius_fold ds e.word (r 5) vertices _ (palette 5 (by decide))
  intro l hl eq
  have l7 : l<7:=List.mem_range.mp hl
  have ok:=List.all_eq_true.mp allOK _ (List.mem_map_of_mem hl)
  have m:=ObserverInterval.metric_rep (by decide : 0<stride) real (ag _ l7) ok
  rw [edge _ l7,eq] at m
  simpa only [ds,map_vertices _ _ l7] using m

theorem same_row_same_observer (M : Model) (grade : seedCharts M=true) (t : Triple)
    (good : t∈(frame M).good) (p : Nat → Point) (w z : Point) (coord : ∀ i,i<7 → Represents stride (site M i) (p i))
    (equal : ∀ i,i<7 → dist2 w (p i)=dist2 z (p i)) : w=z := by
  obtain ⟨_,out⟩:=List.mem_filter.mp good
  have member:= (List.mem_filter.mp good).1
  obtain ⟨ia,ib,ic,_⟩:=good_frame M t good
  have trianglesOK:=(Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp grade).1).2
  have detOK:=(Bool.and_eq_true_iff.mp (List.all_eq_true.mp trianglesOK t member)).1
  have dm:=ObserverInterval.det_rep (by decide : 0<stride) (coord _ ia) (coord _ ib) (coord _ ic) detOK
  exact ObserverCharts.unique_observer _ _ _ _ _ (ObserverInterval.nonzero_of_outside dm out)
    (equal _ ia) (equal _ ib) (equal _ ic)

end Erdos132.ObserverPatterns
#print axioms Erdos132.ObserverPatterns.selected_observer_enclosed
#print axioms Erdos132.ObserverPatterns.same_row_same_observer
