import PhysicalObserverSeedCore
import PhysicalObserverIntervalSoundness
import Mathlib.Tactic.IntervalCases

namespace Erdos132.ObserverPatterns
open Erdos132.ObserverCharts (Point dist2)
open Erdos132.ObserverInterval (Represents stride)
open Erdos132.RoundedInterval (Rep)

private theorem encode (a b c d e f g : Bool) :
    ∃ m : Fin 128, vertices.map (bit m.val)=[a,b,c,d,e,f,g] := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> cases g <;> decide

private theorem encode_mask (old : Nat → Bool) :
    ∃ m : Fin 128, ∀ i, i<7 → bit m.val i=old i := by
  obtain ⟨m,hw⟩:=encode (old 0) (old 1) (old 2) (old 3) (old 4) (old 5) (old 6)
  refine ⟨m,?_⟩
  intro i hi
  have h:=congrArg (fun l : List Bool=>l.getD i false) hw
  interval_cases i <;> exact h

private theorem old_or_three : ∀ m : Fin 128,
    5≤(vertices.filter (bit m.val)).length ∨
      triples.any (fun t=> !(bit m.val t.1) && !(bit m.val t.2.1) && !(bit m.val t.2.2))=true := by decide

private theorem small (t : Triple) (h : t∈triples) : t.1<7 ∧ t.2.1<7 ∧ t.2.2<7 := by
  have k : triples.all (fun q=>decide (q.1<7 ∧ q.2.1<7 ∧ q.2.2<7))=true := by decide
  exact of_decide_eq_true (List.all_eq_true.mp k t h)

/-- Every actual observer is assigned to a noncollinear enumerated triple
consisting entirely of old spokes or entirely of common diameter spokes. -/
theorem seed_for_observer (M : Model) (green : seedCharts M=true)
    (p : Nat → Point) (w : Point) (R : ℝ) (old : Nat → Bool)
    (anchors : ∀ i, i<7 → Represents stride (site M i) (p i))
    (rad : Rep stride (outerRadius M) R)
    (fresh : ∀ i, i<7 → old i=false → dist2 w (p i)=R) :
    ∃ t∈triples, usable M t=true ∧
      ((old t.1=true ∧ old t.2.1=true ∧ old t.2.2=true) ∨
       (old t.1=false ∧ old t.2.1=false ∧ old t.2.2=false)) := by
  obtain ⟨previous,masks⟩:=Bool.and_eq_true_iff.mp green
  have controlled:= (Bool.and_eq_true_iff.mp previous).2
  obtain ⟨m,hm⟩:=encode_mask old
  rcases old_or_three m with plenty|three
  · have allowed:=List.all_eq_true.mp masks m.val (List.mem_range.mpr m.isLt)
    have group:=Bool.or_eq_true_iff.mp allowed
    rcases group with few|chart
    · exact False.elim ((Nat.not_lt_of_ge plenty) (of_decide_eq_true few))
    · obtain ⟨t,hit,selected⟩:=List.any_eq_true.mp chart
      obtain ⟨inT,usableT⟩:=List.mem_filter.mp hit
      obtain ⟨ab,c⟩:=Bool.and_eq_true_iff.mp selected
      obtain ⟨a,b⟩:=Bool.and_eq_true_iff.mp ab
      obtain ⟨i,j,k⟩:=small t inT
      exact ⟨t,inT,usableT,Or.inl ⟨(hm _ i).symm.trans a,(hm _ j).symm.trans b,(hm _ k).symm.trans c⟩⟩
  · obtain ⟨t,inT,selected⟩:=List.any_eq_true.mp three
    obtain ⟨ab,c⟩:=Bool.and_eq_true_iff.mp selected
    obtain ⟨a,b⟩:=Bool.and_eq_true_iff.mp ab
    obtain ⟨i,j,k⟩:=small t inT
    have a0 : old t.1=false := by simpa [hm _ i] using a
    have b0 : old t.2.1=false := by simpa [hm _ j] using b
    have c0 : old t.2.2=false := by simpa [hm _ k] using c
    have checked:=List.all_eq_true.mp controlled t inT
    rcases Bool.or_eq_true_iff.mp (Bool.and_eq_true_iff.mp checked).2 with use|exclude
    · exact ⟨t,inT,use,Or.inr ⟨a0,b0,c0⟩⟩
    · exact False.elim (ObserverInterval.commonCircle_false (by decide : 0<stride)
        (anchors _ i) (anchors _ j) (anchors _ k) rad (fresh _ i a0) (fresh _ j b0)
        (fresh _ k c0) exclude)

end Erdos132.ObserverPatterns
#print axioms Erdos132.ObserverPatterns.seed_for_observer
