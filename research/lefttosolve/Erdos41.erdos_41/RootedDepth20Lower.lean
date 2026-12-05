module
prelude
public import RootedDepth20Checks

@[expose] public section

namespace Erdos41.RootedDepth20Lower

abbrev reversedPrefix := RootedDepth20Checks.reversedPrefix
abbrev deadline := RootedDepth20Checks.deadline

/-- No six-term continuation of this prescribed prefix satisfies every strict
cubic deadline in a set with unique three-sums. -/
theorem strict_refuted {P : Nat → Prop} (hP : PrefixTransplant.B3 P) (xs : List Nat)
    (hp : PrefixTransplant.Supported P reversedPrefix) (hx : PrefixTransplant.Supported P xs)
    (hl : xs.length=6) (hf : RootedFrontier.Follows deadline 14 reversedPrefix xs) : False := by
  cases xs with
  | nil => simp at hl
  | cons x ys =>
    obtain ⟨above,cap,tail⟩ := hf
    have first := hx x (by simp)
    have fresh : x ∉ reversedPrefix := fun h => Nat.lt_irrefl _ (above x h)
    have flag : (FrontierBitset.blocked reversedPrefix).testBit x=false := by
      cases h : (FrontierBitset.blocked reversedPrefix).testBit x with
      | false => rfl
      | true => exact False.elim (FrontierBitset.blocked_excludes hP _ hp _ fresh h first)
    have hk := FrontierSearch.listed _ _ _ _ _ RootedDepth20Checks.covers cap above flag
    have killed := RootedDepth20Checks.child_dead x hk
    apply FrontierSearch.refutes FrontierBitset.blocked (FrontierBitset.blocked_excludes hP)
      deadline 5 15 (x::reversedPrefix) ys killed _ _ (by simpa using hl) tail
    · intro a ha
      rcases List.mem_cons.mp ha with rfl | hm
      · exact first
      · exact hp _ hm
    · exact fun a ha => hx _ (List.mem_cons_of_mem _ ha)

end Erdos41.RootedDepth20Lower
#print axioms Erdos41.RootedDepth20Lower.strict_refuted
