prelude
import Support26407BCDESuccessor
import Support26407BCDERow108163063
import Support26407BCDERow440532991
import Support26407BCDERow1762653631
import Support26407BCDERow2147483647
import Support26407BCDERow2242911067
import Support26407BCDERow2258403163
import Support26407BCDERow2751458011
import Support26407BCDERow3524263927

namespace Support26407BCDEChain
open Support26407DirectMasks Support26407PredecessorForcing

/-- All nine listed successors must occur once the four middle named primes occur on Y. -/
theorem forced {V : List Nat} {u v seed : Nat} (h : Support V u v seed)
    (base : anchors .y ⊆ V) (b : 13520383 ∈ V) (c : 13676287 ∈ V)
    (d : 13770751 ∈ V) (e : 16777183 ∈ V) :
    [90424351, 108163063, 440532991, 1762653631, 2147483647, 2242911067, 2258403163, 2751458011, 3524263927] ⊆ V := by
  have k0 := add_known (add_known (add_known (add_known base b) c) d) e
  have p0 := Support26407BCDESuccessor.force90424351 h base b c d e
  have k1 := add_known k0 p0
  have p1 : 108163063 ∈ V := force h (by decide +kernel) k1 Support26407BCDERow108163063.checked
  have k2 := add_known k1 p1
  have p2 : 440532991 ∈ V := force h (by decide +kernel) k2 Support26407BCDERow440532991.checked
  have k3 := add_known k2 p2
  have p3 : 1762653631 ∈ V := force h (by decide +kernel) k3 Support26407BCDERow1762653631.checked
  have k4 := add_known k3 p3
  have p4 : 2147483647 ∈ V := force h (by decide +kernel) k4 Support26407BCDERow2147483647.checked
  have k5 := add_known k4 p4
  have p5 : 2242911067 ∈ V := force h (by decide +kernel) k5 Support26407BCDERow2242911067.checked
  have k6 := add_known k5 p5
  have p6 : 2258403163 ∈ V := force h (by decide +kernel) k6 Support26407BCDERow2258403163.checked
  have k7 := add_known k6 p6
  have p7 : 2751458011 ∈ V := force h (by decide +kernel) k7 Support26407BCDERow2751458011.checked
  have k8 := add_known k7 p7
  have p8 : 3524263927 ∈ V := force h (by decide +kernel) k8 Support26407BCDERow3524263927.checked
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact p0
  · exact p1
  · exact p2
  · exact p3
  · exact p4
  · exact p5
  · exact p6
  · exact p7
  · exact p8

#print axioms forced
end Support26407BCDEChain
