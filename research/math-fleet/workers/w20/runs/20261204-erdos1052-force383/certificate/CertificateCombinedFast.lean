import Mathlib

/- Compose the separately checked truncated enumeration and abundance floor.
    The cutoff is exposed once, before both candidate generation and testing. -/
namespace FleetCertificate

def childrenCombinedFast (bad : ℕ → Bool) (s : State) : Option (List State) :=
  forceChildNat (cutoff s) (fun U =>
    if decide (s.needDen < s.needNum ∧ U + 1 < 2 ^ exponentLimit ∧ U < huge ∧ 3 < s.lower) then
      forceChildNat (abundanceFloor (2 ^ s.exponent) (9 * s.budget)) (fun F =>
        collectValidChildren (choiceActiveAt bad s.lower U F) (choiceValid s)
          (fun c => c.child s) ((truncatedDivisors ((U + 1) / 2) s.tokens).eraseDups.flatMap
            (fun d => choiceRange d s.lower U exponentLimit 1)))
    else none)

theorem childrenCombinedFast_eq (bad : ℕ → Bool) (s : State) :
    childrenCombinedFast bad s = children bad s := by
  have pred : choiceActiveAt bad s.lower (cutoff s)
      (abundanceFloor (2 ^ s.exponent) (9 * s.budget)) = choiceActive bad s :=
    funext (choiceActiveAt_eq bad s)
  have raw := rawChoicesTruncated_eq s
  simp only [rawChoicesTruncated, forceChildNat_eq] at raw
  rw [← childrenFused_eq]
  simp only [childrenCombinedFast, forceChildNat_eq, pred, raw, childrenFused, stepGate] <;> rfl

end FleetCertificate
