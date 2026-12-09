import EightGraphGeometry
import WheelSupport
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Tauto

namespace Erdos19.EightGraph
open scoped BigOperators
open Erdos19.EightLines

variable {P : Type*} [DecidableEq P]

def unionOf (rows : Vertex → Finset P) := (Finset.univ : Finset Vertex).biUnion rows

private theorem reordered_union (rows : Vertex → Finset P) (a : Order) :
    unionOf (fun i => rows (a.f i))=unionOf rows := by
  ext x
  simp only [unionOf,Finset.mem_biUnion,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨i,hi⟩
    exact ⟨a.f i,hi⟩
  · rintro ⟨i,hi⟩
    exact ⟨a.inv i,by simpa only [a.right] using hi⟩

private theorem union_eight (r : Vertex → Finset P) :
    unionOf r=r 0∪r 1∪r 2∪r 3∪r 4∪r 5∪r 6∪r 7 := by
  ext x
  simp only [unionOf,Finset.mem_biUnion,Finset.mem_univ,true_and,Finset.mem_union]
  constructor
  · rintro ⟨i,h⟩
    fin_cases i <;> tauto
  · rintro ((((((h|h)|h)|h)|h)|h)|h)|h
    · exact ⟨0,h⟩
    · exact ⟨1,h⟩
    · exact ⟨2,h⟩
    · exact ⟨3,h⟩
    · exact ⟨4,h⟩
    · exact ⟨5,h⟩
    · exact ⟨6,h⟩
    · exact ⟨7,h⟩

private theorem sum_eight (r : Vertex → Nat) :
    r 0+r 1+r 2+r 3+r 4+r 5+r 6+r 7=∑ i : Vertex,r i := by
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
  ac_rfl

/-- The exceptional witness is in geometric rim order. Its five consecutive
intersections, five disjoint diagonals and fifteen hub-rim intersections
are direct consequences of the checked 28-bit graph representation. -/
theorem support_of_wheel {rows : Vertex → Finset P} {a : Order}
    (real : Realizes (physicalBits rows) a .wheel)
    (budget : (∑ i : Vertex,(rows i).card)≤26) : (unionOf rows).card≤12 := by
  let r :=fun i : Vertex => rows (a.f i)
  let R : Rim P :=
    { a:=r 0,b:=r 1,c:=r 2,d:=r 3,e:=r 4
      ab:=forced_meet real 0 1 (by decide)
      bc:=forced_meet real 1 2 (by decide)
      cd:=forced_meet real 2 3 (by decide)
      de:=forced_meet real 3 4 (by decide)
      ea:=forced_meet real 4 0 (by decide)
      ac:=forced_disjoint real 0 2 (by decide)
      ce:=forced_disjoint real 2 4 (by decide)
      eb:=forced_disjoint real 4 1 (by decide)
      bd:=forced_disjoint real 1 3 (by decide)
      da:=forced_disjoint real 3 0 (by decide) }
  have meet5 : R.Meets (r 5) :=
    ⟨forced_meet real 5 0 (by decide),forced_meet real 5 1 (by decide),
     forced_meet real 5 2 (by decide),forced_meet real 5 3 (by decide),forced_meet real 5 4 (by decide)⟩
  have meet6 : R.Meets (r 6) :=
    ⟨forced_meet real 6 0 (by decide),forced_meet real 6 1 (by decide),
     forced_meet real 6 2 (by decide),forced_meet real 6 3 (by decide),forced_meet real 6 4 (by decide)⟩
  have meet7 : R.Meets (r 7) :=
    ⟨forced_meet real 7 0 (by decide),forced_meet real 7 1 (by decide),
     forced_meet real 7 2 (by decide),forced_meet real 7 3 (by decide),forced_meet real 7 4 (by decide)⟩
  have total : R.incidences+(r 5).card+(r 6).card+(r 7).card≤26 := by
    change (r 0).card+(r 1).card+(r 2).card+(r 3).card+(r 4).card+(r 5).card+(r 6).card+(r 7).card≤26
    rw [sum_eight (fun i => (r i).card)]
    exact (Equiv.sum_comp a.equiv (fun j => (rows j).card)).le.trans budget
  have cap:=wheel_support_at_most_twelve R (r 5) (r 6) (r 7) meet5 meet6 meet7 total
  rw [←reordered_union rows a,union_eight]
  exact cap

#print axioms support_of_wheel
end Erdos19.EightGraph
