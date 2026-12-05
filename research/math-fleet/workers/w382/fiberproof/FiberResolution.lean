import CrossRows
import GeometrySegments

namespace Erdos142Interval90.FiberResolution
open FourTermInterval CatalogueCNF CrossRows

/-- The test selects column zero exactly at the named support positions. -/
def pairColumn (m i : Nat) : Nat := if m.testBit i then 1 else 0

theorem impossible_edge {e o : Nat → Bool} {m fixed : Nat} (z : Step)
    (mix : Mixed e o 45) (inc : Contains e 45 fixed)
    (hit : (blocked fixed (pairColumn m) z).testBit 0 = true) : ¬ Contains o 45 m := by
  intro contained
  have valid (j : Nat) (hj : j < 45) (bit : (pairColumn m j).testBit 0 = true) : o j = true := by
    cases hm : m.testBit j with
    | true => exact contained j hj hm
    | false => simp [pairColumn,hm] at bit
  have missing := clear_step mix inc valid z
  simp [hit] at missing

structure Edge where
  support : Nat
  row : Step

def approved (fixed : Nat) (e : Edge) : Bool :=
  (blocked fixed (pairColumn e.support) e.row).testBit 0

theorem odd_bound {fixed k : Nat} {rows : List Edge}
    (checked : rows.all (approved fixed) = true)
    (coverage : ∀ {o : Nat → Bool}, Free o 45 → k ≤ count o 0 45 →
      ∃ m ∈ rows.map Edge.support, Contains o 45 m)
    {s : Nat → Bool} (free : Free s 90) (inc : Contains (part s 0) 45 fixed) :
    count (part s 1) 0 45 < k := by
  apply Nat.lt_of_not_ge
  intro enough
  obtain ⟨m,member,present⟩ := coverage (part_free (n:=45) (b:=1) free (by decide)) enough
  obtain ⟨edge,he,rfl⟩ := List.mem_map.mp member
  exact impossible_edge edge.row (mixed_of_free free) inc (List.all_eq_true.mp checked edge he) present

#print axioms impossible_edge
#print axioms odd_bound
end Erdos142Interval90.FiberResolution
