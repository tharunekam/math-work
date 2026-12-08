prelude
import Support26407PackingDP
import Init.Data.Array.Lemmas

namespace Support26407PackingPrices
open Support26407PackingDP

/-- Ascending ordinary anchors, per-anchor prices, one weight for every
subset in little-endian order, and the claimed total including mask zero. -/
structure PriceRow where
  mask : Nat
  anchors : List Nat
  prices : List Nat
  weights : Array Nat
  upper : Nat

def PriceRow.full (r : PriceRow) := 2^r.anchors.length-1

def PriceRow.weight (r : PriceRow) (s : Nat) := r.weights[s]?.getD 0

def PriceRow.valid (r : PriceRow) : Bool :=
  decide (r.anchors.length = r.prices.length ∧ r.weights.size = r.full+1) &&
  checkCharges r.full r.weight r.prices &&
  decide (r.weight 0 + charges r.prices r.full = r.upper)

/-- Disjoint chains using ordinary anchors incur no more than the certified
upper bound, including the separately aggregated anchor-free contribution. -/
theorem PriceRow.bounds {r : PriceRow} (valid : r.valid = true) (chosen : List Nat)
    (contained : ∀ s ∈ chosen, s ≠ 0 ∧ s &&& r.full = s)
    (disjoint : chosen.Pairwise (fun a b => a &&& b = 0)) :
    r.weight 0 + (chosen.map r.weight).sum ≤ r.upper := by
  obtain ⟨checks, total⟩ := Bool.and_eq_true_iff.mp valid
  have certified := (Bool.and_eq_true_iff.mp checks).2
  have bound := packing_le_charges certified (Nat.le_refl _) chosen contained disjoint
  exact Nat.le_trans (Nat.add_le_add_left bound _) (Nat.le_of_eq (of_decide_eq_true total))

#print axioms PriceRow.bounds
end Support26407PackingPrices
