import Repeated41TailRowsPart0
import Repeated41TailRowsPart1
import Repeated41TailRowsPart2
import Repeated41TailRowsPart3
import Repeated41TailRowsPart4
import Repeated41TailRowsPart5
import Repeated41TailRowsPart6
import Repeated41TailRowsPart7

namespace Repeated41TailRowsAll
open Repeated41TailRows

set_option maxRecDepth 8192

private def parts : List (List (List (Nat × List Nat))) :=
  [Repeated41TailRowsPart0.groups, Repeated41TailRowsPart1.groups, Repeated41TailRowsPart2.groups, Repeated41TailRowsPart3.groups, Repeated41TailRowsPart4.groups, Repeated41TailRowsPart5.groups, Repeated41TailRowsPart6.groups, Repeated41TailRowsPart7.groups]

/-- The input table ordered by increasing half-exponent divisor. -/
def groups : List (List (Nat × List Nat)) := parts.flatten

theorem certified {g row} (hg : g ∈ groups) (hr : row ∈ g) : rowB row=true := by
  obtain ⟨part,hp,hm⟩ := List.mem_flatten.mp hg
  simp only [parts, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Repeated41TailRowsPart0.certified hm hr
  · exact Repeated41TailRowsPart1.certified hm hr
  · exact Repeated41TailRowsPart2.certified hm hr
  · exact Repeated41TailRowsPart3.certified hm hr
  · exact Repeated41TailRowsPart4.certified hm hr
  · exact Repeated41TailRowsPart5.certified hm hr
  · exact Repeated41TailRowsPart6.certified hm hr
  · exact Repeated41TailRowsPart7.certified hm hr

theorem row_count : (groups.map List.length).sum=1646 := by decide +kernel

end Repeated41TailRowsAll
