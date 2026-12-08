import PhysicalObserverTallies
import PhysicalObserverSelectedRows

namespace Erdos132.ObserverPatterns
open Erdos132.RoundedInterval
open Erdos132.ObserverInterval (stride brackets metric)

theorem finish_contains (F : Frame) (cap : Nat) (a : Observer) (prior : List Observer)
    (di : Box) (cs : List Nat) (color : Observer → Observer → Nat) (r : Nat → ℝ)
    (continue : Box → List Nat → Bool) (current : Rep stride di (r 5))
    (palette : ∀ c,c<6 → Rep stride (radius F c) (r c))
    (edges : ∀ b∈prior,color a b<6 ∧ Rep stride (metric stride a.pos b.pos) (r (color a b)))
    (after : fits cap (edgeTallies color a prior cs)=true)
    (next : ∀ v,Rep stride v (r 5) → continue v (edgeTallies color a prior cs)=true) :
    finishEdges F cap a continue prior di cs=true := by
  induction prior generalizing di cs with
  | nil => exact next di current
  | cons b bs ih =>
    let c:=color a b
    let v:=metric stride a.pos b.pos
    obtain ⟨cb,real⟩:=edges b (.head _)
    have pair : Rep stride v (r c):=real
    have rest (other : Observer) (h : other∈bs) := edges other (.tail _ h)
    have now : fits cap (bump cs c)=true :=
      fits_before_additions cap bs (color a) (bump cs c) after
    apply List.any_eq_true.mpr
    refine ⟨c,List.mem_range.mpr cb,Bool.and_eq_true_iff.mpr ⟨now,?_⟩⟩
    by_cases eq : c=5
    · have rr : Rep stride v (r 5):=eq ▸ pair
      have go:=ih (brackets v di) (bump cs c) (ObserverInterval.brackets_rep rr current) rest after next
      simpa only [if_pos eq,disjoint_false rr current,Bool.not_false,Bool.true_and] using go
    · have go:=ih di (bump cs c) current rest after next
      simpa only [if_neg eq,disjoint_false pair (palette c cb),Bool.not_false,Bool.true_and] using go

def MeasuredPlan (color : Observer → Observer → Nat) (r : Nat → ℝ) :
    List Observer → List Observer → Prop
  | [], _ => True
  | a::as, prior =>
    Rep stride a.rad (r 5) ∧
      (∀ b∈prior,color a b<6 ∧ Rep stride (metric stride a.pos b.pos) (r (color a b))) ∧
      MeasuredPlan color r as (a::prior)

/-- An ordered sublist with one common true diameter, consistent real edge
measurements, and admissible final global pair counts must be accepted. -/
theorem extend_contains (F : Frame) (cap : Nat) (color : Observer → Observer → Nat) (r : Nat → ℝ)
    (selected pool prior : List Observer) (di : Box) (cs : List Nat)
    (inPool : selected.Sublist pool) (all : MeasuredPlan color r selected prior)
    (diam : Rep stride di (r 5)) (palette : ∀ c,c<6 → Rep stride (radius F c) (r c))
    (counts : fits cap (finalTallies color selected prior cs)=true) :
    extend F cap selected.length pool prior di cs=true := by
  induction selected generalizing pool prior di cs with
  | nil => rfl
  | cons a rest ih =>
    obtain ⟨suffix,member,sub⟩:=chosen_tail a rest pool inPool
    obtain ⟨radiusA,edges,plan⟩:=all
    have c1:=fits_before_final color cap rest (a::prior)
      (edgeTallies color a prior (addSpokes cs a.word)) counts
    have spokes:=fits_before_additions cap prior (color a) (addSpokes cs a.word) c1
    have child : finishEdges F cap a (fun u n=>extend F cap rest.length suffix (a::prior) u n)
        prior (brackets di a.rad) (addSpokes cs a.word)=true := by
      apply finish_contains F cap a prior (brackets di a.rad) (addSpokes cs a.word) color r _
        (ObserverInterval.brackets_rep diam radiusA) palette edges c1
      intro u hu
      exact ih suffix (a::prior) u (edgeTallies color a prior (addSpokes cs a.word)) sub plan hu counts
    apply List.any_eq_true.mpr
    refine ⟨(a,suffix),member,?_⟩
    simpa only [decide_eq_true sub.length_le,disjoint_false diam radiusA,Bool.not_false,Bool.true_and,
      spokes] using child

theorem finite_cap_excludes (M : Model) (es : List Entry) (grade : noCappedFive M es=true)
    (r : Nat → ℝ) (edgeColor : Observer → Observer → Nat) (chosen : List Observer)
    (five : chosen.length=5) (sub : chosen.Sublist (es.map (makeObserver (frame M))))
    (physical : MeasuredPlan edgeColor r chosen []) (radii : ∀ c,c<6 → Rep stride (radius (frame M) c) (r c))
    (cap : fits 15 (finalTallies edgeColor chosen [] (initial M))=true) : False := by
  have excluded : extend (frame M) 15 5 (es.map (makeObserver (frame M))) [] (radius (frame M) 5)
      (initial M)=false := by simpa using (Bool.and_eq_true_iff.mp grade).2
  have included:=extend_contains (frame M) 15 edgeColor r chosen _ [] (radius (frame M) 5)
    (initial M) sub physical (radii 5 (by decide)) radii cap
  rw [five,excluded] at included
  contradiction

end Erdos132.ObserverPatterns
#print axioms Erdos132.ObserverPatterns.finish_contains
#print axioms Erdos132.ObserverPatterns.extend_contains
#print axioms Erdos132.ObserverPatterns.finite_cap_excludes
