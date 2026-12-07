import MathFleet.W406.SharpChildren
import MathFleet.W406.RegisteredCutoff

/-! A W114 witness for the given registered prime implies an authentic
priced cutoff on each explicitly constructed 41-edge continuation.
TheBarLab supplied the registered recurrence, W43/W36 the starting states,
and W114 the derivation and witness equivalence. -/
namespace MathFleet.W406.FullFuel.SharpChildren
open Finset MathFleet.W406.RegisteredEndpoint MathFleet.W406.TraceRatio MathFleet.W114

set_option maxRecDepth 65536
set_option maxHeartbeats 15000000

private abbrev liveState (s : Position) : Prop :=
  Derives s.remaining s.floor s.threes s.scale s.support

private theorem zero_dead (s : Position) (zero : s.remaining = 0) : ¬ liveState s := by
  change ¬ Derives s.remaining s.floor s.threes s.scale s.support
  rw [zero]
  exact fun impossible => impossible

private def admissible (p : Nat) : Bool :=
  decide (1 ≤ twos (p+1) ∧ 2^(twos (p+1)) ≤ p+1 ∧
    p ∉ ({23,137,547} : Finset Nat))

private theorem priced_tail {family : List (List Nat)} {initial word : List Nat}
    (allGood : family.all (fun qs => qs.all admissible) = true)
    (member : word ∈ family) (crossing : WithinTail initial (EdgeLoss liveState) word) :
    WithinTail initial PricedCut word := by
  refine mapWithinTail (qs := word) (A := EdgeLoss liveState) ?_ crossing
  intro p hp ps loss
  have wordGood := List.all_eq_true.mp allGood word member
  have pGood := List.all_eq_true.mp wordGood p hp
  exact priced_at_derivation_loss (of_decide_eq_true pGood) loss

private theorem eligible191 : words191.all (fun qs => qs.all admissible) = true := by
  decide +kernel

theorem priced191 (witness : HasWitness 41 191 0 (2^45) ({13,43,47,61,127,151,191} : Finset Nat))
    {word : List Nat} (member : word ∈ words191) : WithinTail prefix191 PricedCut word := by
  have live : liveState base191 := by
    change Derives base191.remaining base191.floor base191.threes base191.scale base191.support
    obtain ⟨level, floor, threes, scale, support⟩ := coordinates191
    rw [level, floor, threes, scale, support]
    exact hasWitness_derives witness
  exact priced_tail eligible191 member (crossings191 liveState live zero_dead member)

#print axioms priced191

private theorem eligible257 : words257.all (fun qs => qs.all admissible) = true := by
  decide +kernel

theorem priced257 (witness : HasWitness 41 257 0 (2^40) ({13,47,61,127,151,257} : Finset Nat))
    {word : List Nat} (member : word ∈ words257) : WithinTail prefix257 PricedCut word := by
  have live : liveState base257 := by
    change Derives base257.remaining base257.floor base257.threes base257.scale base257.support
    obtain ⟨level, floor, threes, scale, support⟩ := coordinates257
    rw [level, floor, threes, scale, support]
    exact hasWitness_derives witness
  exact priced_tail eligible257 member (crossings257 liveState live zero_dead member)

#print axioms priced257

private theorem eligible281 : words281.all (fun qs => qs.all admissible) = true := by
  decide +kernel

theorem priced281 (witness : HasWitness 41 281 0 (2^40) ({13,43,61,127,151,281} : Finset Nat))
    {word : List Nat} (member : word ∈ words281) : WithinTail prefix281 PricedCut word := by
  have live : liveState base281 := by
    change Derives base281.remaining base281.floor base281.threes base281.scale base281.support
    obtain ⟨level, floor, threes, scale, support⟩ := coordinates281
    rw [level, floor, threes, scale, support]
    exact hasWitness_derives witness
  exact priced_tail eligible281 member (crossings281 liveState live zero_dead member)

#print axioms priced281

end MathFleet.W406.FullFuel.SharpChildren
