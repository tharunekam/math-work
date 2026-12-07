import Mathlib

namespace FleetHelpers.ForcedElevenArithmetic

open Finset

/-- If every point belongs to at least two of three neighbourhoods, the
sum of the three neighbourhood sizes is at least twice the size of the set. -/
theorem threeNeighbourhoods {V : Type*} [DecidableEq V] (R A B C : Finset V)
    (aR : A ⊆ R) (bR : B ⊆ R) (cR : C ⊆ R)
    (ab : R ⊆ A ∪ B) (ac : R ⊆ A ∪ C) (bc : R ⊆ B ∪ C) :
    2 * R.card ≤ A.card + B.card + C.card := by
  classical
  have sep (X Y : Finset V) (cover : R ⊆ X ∪ Y) : Disjoint (R \ X) (R \ Y) := by
    apply disjoint_left.mpr
    intro v hx hy
    rcases mem_union.mp (cover (mem_sdiff.mp hx).1) with h | h
    · exact (mem_sdiff.mp hx).2 h
    · exact (mem_sdiff.mp hy).2 h
  have dab := sep A B ab
  have dac := disjoint_left.mp (sep A C ac)
  have dbc := disjoint_left.mp (sep B C bc)
  have ds : Disjoint ((R \ A) ∪ (R \ B)) (R \ C) := by
    apply disjoint_left.mpr
    intro v h z
    rcases mem_union.mp h with x | y
    · exact dac x z
    · exact dbc y z
  have sub : ((R \ A) ∪ (R \ B)) ∪ (R \ C) ⊆ R := by
    intro v h
    rcases mem_union.mp h with ab | c
    · rcases mem_union.mp ab with a | b
      · exact (mem_sdiff.mp a).1
      · exact (mem_sdiff.mp b).1
    · exact (mem_sdiff.mp c).1
  have total := card_le_card sub
  rw [card_union_of_disjoint ds, card_union_of_disjoint dab] at total
  have ha := card_sdiff_add_card_eq_card aR
  have hb := card_sdiff_add_card_eq_card bR
  have hc := card_sdiff_add_card_eq_card cR
  omega

/-- The complete row-cap count for the 13 common vertices and three outsiders. -/
theorem tightPairCount (S k : Int)
    (bound : 2 * (331 + S) + 471 - 15 * S ≤ 78 * 9 + k + 39 * 10 + 3 * 9) :
    14 - 13 * S ≤ k := by omega

/-- The regular common vertex has only one unit to spend between its missing
root incidence and its deficit from the fifteen signed codegree bounds at S=3. -/
theorem oneLoss (mu missing signedDeficit : Nat)
    (incidence : mu + 19 = 80 + missing)
    (row : 79 + mu + signedDeficit = 138 + 3) :
    (mu = 61 ∧ missing = 0 ∧ signedDeficit = 1) ∨
    (mu = 62 ∧ missing = 1 ∧ signedDeficit = 0) := by omega

/-- The old pair has at most one exceptional eligible point among the other
double neighbours. All quantities are counted on the old sixteen vertices. -/
theorem doubleBound (t e c blank deficit : Nat)
    (balance : blank + deficit ≤ 1) (lower : 8 + e ≤ c + deficit)
    (upper : c + t ≤ 15 + blank) : t + e ≤ 8 := by omega

theorem fullMixedBound (t e c : Nat) (lower : 8 + e ≤ c)
    (upper : c + t ≤ 15) : t + e ≤ 7 := by omega

/-- Given the marked deletion deficits, the regular and outside counts are
forced by the three simultaneous double-spoke bounds. -/
theorem tenRegular (r outsideExcess d0 d1 d2 : Nat) (rMin : 10 ≤ r)
    (cover : 2 * r ≤ d0 + d1 + d2)
    (caps : d0 + d1 + d2 + outsideExcess ≤ 21)
    (budget : 13 + outsideExcess ≤ r + 3) :
    r = 10 ∧ outsideExcess = 0 := by omega

theorem singleSpokeCounts (x y z : Nat) (ordered : x ≤ y ∧ y ≤ z)
    (each : 3 ≤ x) (total : x + y + z ≤ 10) :
    x = 3 ∧ y = 3 ∧ (z = 3 ∨ z = 4) := by omega

/-- At equality every eligible third vertex has to occur in the old pair link. -/
theorem exhaustEligible {V : Type*} (neighbours permitted : Finset V)
    (within : neighbours ⊆ permitted) (h : permitted.card ≤ neighbours.card) :
    ∀ z ∈ permitted, z ∈ neighbours := by
  intro z hz
  have e := eq_of_subset_of_card_le within h
  exact e.symm ▸ hz

theorem noTenthDouble (oldCodegree blank deficit : Nat)
    (one : blank + deficit ≤ 1) (forced : 8 ≤ oldCodegree + deficit)
    (eligible : oldCodegree ≤ 6 + blank) : False := by omega

#print axioms threeNeighbourhoods
#print axioms tightPairCount
#print axioms oneLoss
#print axioms doubleBound
#print axioms fullMixedBound
#print axioms tenRegular
#print axioms singleSpokeCounts
#print axioms exhaustEligible
#print axioms noTenthDouble

end FleetHelpers.ForcedElevenArithmetic
