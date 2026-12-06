import GeometrySegments
import CrossingMatrix

namespace Erdos142Interval90.CentralResolution
open FourTermInterval FourTermInterval.Extrema Erdos142Interval90.CatalogueCNF
open Erdos142Interval90.CrossingMatrix Erdos142Interval90.TruthColumns

/-- Each left support is paired with an actual progression that its presence would complete. -/
structure Edge where
  support : Nat
  row : CrossingMatrix.Row

def Edge.check (core : Nat) (e : Edge) : Bool :=
  e.row.points.all (fun p => if p < 45 then e.support.testBit p else core.testBit (p-45))

theorem Edge.missing {core : Nat} (e : Edge) (checked : e.check core = true)
    {s : Nat → Bool} (free : Free s 90) (right : Contains (fun j => s (45+j)) 45 core) :
    ¬ Contains s 45 e.support := by
  intro left
  have selected (p : Nat) (inside : p < 90) (member : p ∈ e.row.points) : s p = true := by
    have h := List.all_eq_true.mp checked p member
    by_cases early : p < 45
    · exact left p early (by simpa only [if_pos early] using h)
    · have hit : core.testBit (p-45) = true := by simpa only [if_neg early] using h
      have known := right (p-45) (by omega) hit
      change s (45+(p-45)) = true at known
      simpa only [show 45+(p-45)=p by omega] using known
  have room := e.row.inside
  exact free e.row.start e.row.step e.row.positive room
    (selected _ (by omega) (by simp [CrossingMatrix.Row.points]))
    (selected _ (by omega) (by simp [CrossingMatrix.Row.points]))
    (selected _ (by omega) (by simp [CrossingMatrix.Row.points]))
    (selected _ room (by simp [CrossingMatrix.Row.points]))

theorem bound {core : Nat} (edges : List Edge) (checked : edges.all (Edge.check core) = true)
    (coverage : ∀ {s : Nat → Bool}, Free s 45 → 20 ≤ count s 0 45 →
      ∃ m ∈ edges.map Edge.support, Contains s 45 m)
    {s : Nat → Bool} (free : Free s 90) (shared : mask s 45 45 &&& core = core) :
    count s 0 45 ≤ 19 := by
  have right : Contains (fun j => s (45+j)) 45 core := by
    intro j inside bit
    have h := congrArg (fun w : Nat => w.testBit j) shared
    simpa only [Nat.testBit_and, bit, Bool.and_true, mask_testBit s 45 45 j inside] using h
  have localFree : Free s 45 := by
    intro a d positive room
    exact free a d positive (by omega)
  apply Nat.le_of_not_lt
  intro high
  obtain ⟨m, member, present⟩ := coverage localFree (by omega)
  obtain ⟨edge, he, same⟩ := List.mem_map.mp member
  rw [←same] at present
  exact edge.missing (List.all_eq_true.mp checked edge he) free right present

end Erdos142Interval90.CentralResolution
