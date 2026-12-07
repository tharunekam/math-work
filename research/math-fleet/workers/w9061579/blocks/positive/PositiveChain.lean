prelude
import ChainGeometry
import TableBridge

namespace A087597.PositiveChain
open A087597.BarePrefix
open A087597.TableBridge
open A087597.ChainGeometry

/-- The three positive decimal prefixes are all members of A087597. -/
def Chain (z : Nat) : Prop :=
  0 < z/100 ∧ Term (z/100) ∧ Term (z/10) ∧ Term z

theorem triangle_chain_candidates {z : Nat} (start : 0 < z/100)
    (first : Tri (z/100)) (middle : Tri (z/10)) (last : Tri z) :
    z = 105 ∨ z = 153 ∨ z = 666 := by
  cases first with
  | intro n hn =>
    cases middle with
    | intro s hs =>
      cases last with
      | intro k hk =>
        have bounds := finite_bounds hn hs hk
        have pos : 100 ≤ z := Nat.le_trans
          (Nat.mul_le_mul_left 100 (show 1 ≤ z/100 from start)) (Nat.mul_div_le z 100)
        have top : z ≤ 13699 := Nat.le_of_lt_succ bounds.2.2.2
        have hm : hasIndexBelow 54 (z/10) = true := hasIndexBelow_of_index bounds.2.1 hs
        have hp : hasIndexBelow 17 (z/100) = true := hasIndexBelow_of_index bounds.1 hn
        have accepted : isThreePrefixEnd k = true := by
          unfold isThreePrefixEnd
          rw [hk]
          change Bool.and (Nat.ble 100 z) (Bool.and (Nat.ble z 13699)
            (Bool.and (hasIndexBelow 54 (z/10)) (hasIndexBelow 17 (z/100)))) = true
          rw [Nat.ble_eq_true_of_le pos, Nat.ble_eq_true_of_le top, hm, hp]
          exact Eq.refl true
        have candidates := candidates_of_row bounds.2.2.1 accepted
        rw [hk] at candidates
        exact candidates

/-- Complete characterization for unrestricted positive input. -/
theorem chain_iff {z : Nat} : Chain z ↔ z = 105 ∨ z = 666 := by
  constructor
  case mp =>
    intro h
    have opts := triangle_chain_candidates h.1 h.2.1.1 h.2.2.1.1 h.2.2.2.1
    cases opts with
    | inl yes => exact Or.inl yes
    | inr rest =>
      cases rest with
      | inr yes => exact Or.inr yes
      | inl bad =>
        have ht := h.2.2.2.2
        rw [bad, image153] at ht
        cases ht with
        | intro v hv => exact False.elim ((triangle_ne_42 v) hv)
  case mpr =>
    intro opts
    cases opts with
    | inl yes =>
      rw [yes]
      exact ⟨(show 0 < 105/100 by decide), chain105⟩
    | inr yes =>
      rw [yes]
      exact ⟨(show 0 < 666/100 by decide), chain666⟩

#print axioms triangle_chain_candidates
#print axioms chain_iff
end A087597.PositiveChain

