import SparseFresh
import ClassifierStripTags

/-! # The concrete forty incidence marks and ten distance marks
Session sess-20261210-0059-a615. -/
namespace Cage70.Strip.Search
open Erdos64Cage35 Cage70.Geometry Cage70.Geometry.RootDistance Cage70.PerfectStrip

def edgeList : List (Site × Site) :=
  [((0,0),(0,1)),((0,1),(0,2)),((0,2),(0,3)),((0,3),(0,4)),
   ((0,0),(1,0)),((0,4),(1,4)),((1,0),(1,1)),((1,1),(1,2)),
   ((1,2),(1,3)),((1,3),(1,4)),((1,0),(2,0)),((1,4),(2,4)),
   ((2,0),(2,1)),((2,1),(2,2)),((2,2),(2,3)),((2,3),(2,4)),
   ((2,0),(3,0)),((2,4),(3,4)),((3,0),(3,1)),((3,1),(3,2)),
   ((3,2),(3,3)),((3,3),(3,4)),((3,0),(4,0)),((3,4),(4,4)),
   ((4,0),(4,1)),((4,1),(4,2)),((4,2),(4,3)),((4,3),(4,4)),
   ((4,0),(5,0)),((4,4),(5,4)),((5,0),(5,1)),((5,1),(5,2)),
   ((5,2),(5,3)),((5,3),(5,4)),((5,0),(6,0)),((5,4),(6,4)),
   ((6,0),(6,1)),((6,1),(6,2)),((6,2),(6,3)),((6,3),(6,4))]

def crossList : List (Site × Site) :=
  [((0,0),(2,4)),((0,4),(2,0)),((1,0),(3,4)),((1,4),(3,0)),
   ((2,0),(4,4)),((2,4),(4,0)),((3,0),(5,4)),((3,4),(5,0)),
   ((4,0),(6,4)),((4,4),(6,0))]

def marked (w : Site × Site) : Prop :=
  w.1.1.val + 2 = w.2.1.val ∧
    (w.1.2 = 0 ∧ w.2.2 = 4 ∨ w.1.2 = 4 ∧ w.2.2 = 0)

instance (w : Site × Site) : Decidable (marked w) := by unfold marked; infer_instance

lemma steps_ok : ∀ w ∈ edgeList, Step w.1 w.2 := by decide +kernel
lemma crosses_ok : ∀ w ∈ crossList, marked w := by decide +kernel

def place (dist : Bool) (a b : Bool) (q : Data) (w : Site × Site) : Data :=
  let x := tag a b w.1
  let y := tag a b w.2
  if dist then {q with req := q.req.addD x.1 x.2 y.2}
  else {q with g := q.g.addI x.1 x.2 y.2}

def seed (a b : Bool) : Data :=
  crossList.foldl (place true a b) (edgeList.foldl (place false a b) {})

theorem Ok.fold {R : Inc} {q : Data} {α : Type} (f : Data → α → Data)
    {l : List α} (h : Ok R q)
    (step : ∀ w ∈ l, ∀ t, Ok R t → Ok R (f t w)) : Ok R (l.foldl f q) := by
  induction l generalizing q with
  | nil => exact h
  | cons x xs ih =>
    exact ih (step x (by simp) q h) (fun w hw => step w (List.mem_cons_of_mem _ hw))

theorem seed_ok {R : Inc} (h : ValidInc 35 R) (binary : Binary R) (a b : Bool)
    (edges : ∀ i j, Step i j → Adj R (tag a b i) (tag a b j))
    (cross : ∀ i j : Site, i.1.val + 2 = j.1.val →
      (i.2 = 0 ∧ j.2 = 4 ∨ i.2 = 4 ∧ j.2 = 0) → Far R (tag a b i) (tag a b j)) :
    Ok R (seed a b) := by
  have first : Ok R (edgeList.foldl (place false a b) {}) := by
    apply Ok.fold _ (base_ok h binary)
    intro w hw q hq
    exact hq.addI (edges _ _ (steps_ok w hw)).2
  apply Ok.fold (place true a b) (l := crossList) first
  intro w hw q hq
  obtain ⟨dist,ends⟩ := crosses_ok w hw
  exact hq.addD (cross _ _ dist ends).2

end Cage70.Strip.Search
#print axioms Cage70.Strip.Search.steps_ok
#print axioms Cage70.Strip.Search.crosses_ok
#print axioms Cage70.Strip.Search.seed_ok
