prelude
import Support26407PackingLedger
import Support26407PackingPhysical
import Support26407PackingCosts

/-! The nine-mask result with only the actual chain partition and its
individual search bounds as row-specific analytic hypotheses. -/
namespace Support26407PackingConclusion
open Support26407DirectMasks Support26407PackingRows Support26407PackingLedger
open Support26407PackingPhysical Support26407PackingMass Support26407PackingPrices

def Accounts (outside : List Nat) (r : PriceRow) : Prop :=
  let D := Support26407PackingCosts.denominator outside
  let c := Support26407PackingCosts.cost outside
  ∃ (free : List Nat) (labelled : List (Nat × List Nat)),
    outside.Perm (free ++ labelled.flatMap Prod.snd) ∧
    Force8191Euler.mass c free ≤ r.weight 0 * D ∧
    (∀ pair ∈ labelled, Force8191Euler.mass c pair.2 ≤ r.weight pair.1 * D) ∧
    (∀ s ∈ labelled.map Prod.fst, s ≠ 0 ∧ s &&& r.full = s) ∧
    (labelled.map Prod.fst).Pairwise (fun s t => s &&& t = 0)

private theorem remainder_subset (V K : List Nat) : remainder V K ⊆ V := by
  induction K generalizing V with
  | nil => exact fun _ h => h
  | cons p ps ih =>
    intro t ht
    exact List.mem_of_mem_erase (ih (V.erase p) ht)

/-- The partition, the mask, the scale, the charge assigned to each
ordinary prime, the finite packing optimum and the nine surviving row
labels are fixed. Each chain's specific weight estimate remains explicit. -/
theorem nine_of_chain_estimates (a : Arm) {u v : Nat} (hu : exceptionalFloor ≤ u)
    (hv : exceptionalFloor ≤ v) (V : List Nat) (large : ∀p∈V, 1 < p)
    (base : anchors a ⊆ V)
    (child : ∀p∈V, ∀q, Repeated41TailRows.PrimeDivisors q → q≠2 → q≠41 → q∣p+1 → q∈V)
    (balance : (u+1)*(v+1)*Force8191Euler.eulerNum V = 2*u*v*V.prod)
    (estimates : ∀ r ∈ data a, r.mask = actual a V →
        Accounts (remainder V (core a (actual a V))) r) :
    actual a V ∈ candidates a := by
  let m := actual a V
  let outside := remainder V (core a m)
  have pos (p : Nat) (hp : p ∈ V) : 0 < p := Nat.lt_trans Nat.zero_lt_one (large p hp)
  have hF : 0 < exceptionalFloor := by decide +kernel
  have row := (Support26407PhysicalMask.physical_row a (Nat.lt_of_lt_of_le hF hu)
    (Nat.lt_of_lt_of_le hF hv) V pos base child balance).1
  obtain ⟨r, hr, key⟩ := row_for a (m := m) (List.mem_range.mp (List.mem_filter.mp row).1)
    (upper_pos_of_remaining a m row)
  obtain ⟨free, labelled, partition, freeCap, caps, contained, disjoint⟩ := estimates r hr key
  have small := charge_chains a r hr (Support26407PackingCosts.cost outside)
    (Support26407PackingCosts.denominator outside) partition freeCap caps contained disjoint
  rw [key] at small
  exact physical_candidates a hu hv V pos base child balance
    (Support26407PackingCosts.denominator_pos outside (fun p hp => large p (remainder_subset V _ hp)))
    (Support26407PackingCosts.cost outside) (fun _ hp => Support26407PackingCosts.cover outside hp) small

#print axioms nine_of_chain_estimates
end Support26407PackingConclusion
