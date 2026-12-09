prelude
import Support26407BCDETenth
import Support26407BCDETailConsequences

namespace Support26407BCDEFullChain
open Support26407DirectMasks Support26407PredecessorForcing

/-- The fixed support, the seven Y anchors, the four middle named primes, and
the thirteen forced successors, in their forcing order. -/
def core : List Nat := Repeated41TailEulerOvershoot.fixed ++
    ([26407,131071,262111,524287,524221,671743,4194271] ++
     [13520383,13676287,13770751,16777183] ++
     [90424351,108163063,440532991,1762653631,2147483647,2242911067,2258403163,
      2751458011,3524263927,7414796863,14101229047,1375555903,46297267711])

theorem core_nodup : core.Nodup := by decide +kernel

theorem core_length : core.length = 34 := rfl

/-- The Y anchors and the four positive BCDE memberships suffice for both the
complete positive support list and the exclusion. -/
theorem from_named {V : List Nat} {u v seed : Nat} (h : Support V u v seed)
    (base : anchors .y ⊆ V) (b : 13520383 ∈ V) (c : 13676287 ∈ V)
    (d : 13770751 ∈ V) (e : 16777183 ∈ V) : core ⊆ V ∧ 11005767103 ∉ V := by
  have named := add_known (add_known (add_known (add_known base b) c) d) e
  have nine := Support26407BCDEChain.forced h base b c d e
  have nineCore : Support26407BCDETenth.core ⊆ V := by
    change ((anchors .y ++ [13520383,13676287,13770751,16777183]) ++
      [90424351,108163063,440532991,1762653631,2147483647,2242911067,2258403163,
       2751458011,3524263927]) ⊆ V
    exact List.append_subset.mpr ⟨named,nine⟩
  have tenCore : Support26407BCDETailConsequences.core ⊆ V :=
    add_known nineCore (Support26407BCDETenth.force_from_core h nineCore)
  obtain ⟨first,second,excluded,last⟩ := Support26407BCDETailConsequences.consequences h tenCore
  exact ⟨add_known (add_known (add_known tenCore first) second) last, excluded⟩

/-- From the original short initial Y list, absence of 10747903 selects the
BCDE case and gives the same positive and negative support information. -/
theorem from_initial {V : List Nat} {u v seed : Nat} (h : Support V u v seed)
    (initial : Support26407PredecessorConclusion.initial .y ⊆ V)
    (absent : 10747903 ∉ V) : core ⊆ V ∧ 11005767103 ∉ V := by
  obtain ⟨_,b,c,d,e,_⟩ := Support26407BCDEPhysical.of_named_intersection
    (Support26407PredecessorConclusion.named_intersection .y h initial) absent
  exact from_named h (Support26407PredecessorConclusion.anchors_from_initial .y h initial) b c d e

/-- A list containing the complete core has at least 34 entries. -/
theorem length_of_inclusion {V : List Nat} (known : core ⊆ V) : 34 ≤ V.length := by
  rw [← core_length]
  exact core_nodup.length_le_of_subset known

theorem length_from_named {V : List Nat} {u v seed : Nat} (h : Support V u v seed)
    (base : anchors .y ⊆ V) (b : 13520383 ∈ V) (c : 13676287 ∈ V)
    (d : 13770751 ∈ V) (e : 16777183 ∈ V) : 34 ≤ V.length :=
  length_of_inclusion (from_named h base b c d e).1

theorem length_from_initial {V : List Nat} {u v seed : Nat} (h : Support V u v seed)
    (initial : Support26407PredecessorConclusion.initial .y ⊆ V)
    (absent : 10747903 ∉ V) : 34 ≤ V.length :=
  length_of_inclusion (from_initial h initial absent).1

#print axioms core_nodup
#print axioms core_length
#print axioms from_named
#print axioms from_initial
#print axioms length_of_inclusion
#print axioms length_from_named
#print axioms length_from_initial
end Support26407BCDEFullChain
