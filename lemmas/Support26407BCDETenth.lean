prelude
import Support26407BCDEChain
import Support26407PredecessorConclusion
import Support26407BCDEPhysical
import Support26407BCDETenthRow1
import Support26407BCDETenthRow2
import Support26407BCDETenthRow3
import Support26407BCDETenthRow4
import Support26407BCDETenthRow5
import Support26407BCDETenthRow6

namespace Support26407BCDETenth
open Support26407DirectMasks Support26407PredecessorForcing

/-- The original Y anchors, the four named middle primes, and the nine established successors. -/
def core : List Nat := Repeated41TailEulerOvershoot.fixed ++
    [26407, 131071, 262111, 524287, 524221, 671743, 4194271, 13520383, 13676287, 13770751, 16777183, 90424351, 108163063, 440532991, 1762653631, 2147483647, 2242911067, 2258403163, 2751458011, 3524263927]

private theorem contradict_row {V K A : List Nat} {u v seed : Nat}
    (h : Support V u v seed) {row : Support26407FirstCheck.Row} {pure : Bool}
    (certificate : Support26407BranchValues.Checked K (K ++ A) row pure)
    (distinct : K.Nodup) (known : K ⊆ V) (absent : ∀ p ∈ A, p ∉ V) : False :=
  Support26407PredecessorPhysical.contradict certificate h.distinct distinct known absent
    h.binaryFloor h.otherFloor h.ordinary h.child h.unique h.seedExclusive
    h.binaryCongruence h.squareFree h.balance

/-- The absence of 7414796863 contradicts the physical reciprocal bound in all six rows. -/
theorem force_from_core {V : List Nat} {u v seed : Nat} (h : Support V u v seed)
    (base : core ⊆ V) : 7414796863 ∈ V := by
  apply Classical.byContradiction
  intro absent
  by_cases mem14101229047 : 14101229047 ∈ V
  · by_cases mem1375555903 : 1375555903 ∈ V
    · by_cases mem46297267711 : 46297267711 ∈ V
      · by_cases mem11005767103 : 11005767103 ∈ V
        · by_cases mem370378118731 : 370378118731 ∈ V
          · apply contradict_row h Support26407BCDETenthRow6.checked (by decide +kernel) (add_known (add_known (add_known (add_known (add_known base mem1375555903) mem11005767103) mem14101229047) mem46297267711) mem370378118731)
            intro p hp
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
            rcases hp with rfl
            exact absent
          · apply contradict_row h Support26407BCDETenthRow5.checked (by decide +kernel) (add_known (add_known (add_known (add_known base mem1375555903) mem11005767103) mem14101229047) mem46297267711)
            intro p hp
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
            rcases hp with rfl | rfl
            · exact absent
            · exact mem370378118731
        · apply contradict_row h Support26407BCDETenthRow4.checked (by decide +kernel) (add_known (add_known (add_known base mem1375555903) mem14101229047) mem46297267711)
          intro p hp
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl
          · exact absent
          · exact mem11005767103
      · apply contradict_row h Support26407BCDETenthRow3.checked (by decide +kernel) (add_known (add_known base mem1375555903) mem14101229047)
        intro p hp
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl
        · exact absent
        · exact mem46297267711
    · apply contradict_row h Support26407BCDETenthRow2.checked (by decide +kernel) (add_known base mem14101229047)
      intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · exact absent
      · exact mem1375555903
  · apply contradict_row h Support26407BCDETenthRow1.checked (by decide +kernel) base
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact absent
    · exact mem14101229047

/-- The original nine-successor theorem supplies the core from the four named primes. -/
theorem force7414796863 {V : List Nat} {u v seed : Nat} (h : Support V u v seed)
    (base : anchors .y ⊆ V) (b : 13520383 ∈ V) (c : 13676287 ∈ V)
    (d : 13770751 ∈ V) (e : 16777183 ∈ V) : 7414796863 ∈ V := by
  have nine := Support26407BCDEChain.forced h base b c d e
  have k0 := add_known (add_known (add_known (add_known base b) c) d) e
  have k1 := add_known k0 (show 90424351 ∈ V from nine (by decide))
  have k2 := add_known k1 (show 108163063 ∈ V from nine (by decide))
  have k3 := add_known k2 (show 440532991 ∈ V from nine (by decide))
  have k4 := add_known k3 (show 1762653631 ∈ V from nine (by decide))
  have k5 := add_known k4 (show 2147483647 ∈ V from nine (by decide))
  have k6 := add_known k5 (show 2242911067 ∈ V from nine (by decide))
  have k7 := add_known k6 (show 2258403163 ∈ V from nine (by decide))
  have k8 := add_known k7 (show 2751458011 ∈ V from nine (by decide))
  have k9 := add_known k8 (show 3524263927 ∈ V from nine (by decide))
  exact force_from_core h k9

/-- On the short initial Y branch, absence of 10747903 forces 7414796863. -/
theorem from_initial {V : List Nat} {u v seed : Nat} (h : Support V u v seed)
    (known : Support26407PredecessorConclusion.initial .y ⊆ V)
    (absent : 10747903 ∉ V) : 7414796863 ∈ V := by
  obtain ⟨_,b,c,d,e,_⟩ := Support26407BCDEPhysical.of_named_intersection
    (Support26407PredecessorConclusion.named_intersection .y h known) absent
  exact force7414796863 h (Support26407PredecessorConclusion.anchors_from_initial .y h known) b c d e

#print axioms force_from_core
#print axioms force7414796863
#print axioms from_initial
end Support26407BCDETenth
