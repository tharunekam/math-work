import Mathlib
namespace FleetCertificate.PowerBands
open W20ShortFactorDispatch
def maskedChildren (s : State) : Option (List State) :=
  forceChildNat (cutoff s) (fun U =>
    if decide (s.needDen < s.needNum ∧ U+1 < 2^exponentLimit ∧ U < huge ∧ 3 < s.lower) then
      forceChildNat (abundanceFloor (2^s.exponent) (9*s.budget)) (fun F =>
        collectValidChildren (choiceActiveAt isComposite s.lower U F) (choiceValid s)
          (fun c => c.child s) ((truncatedDivisors ((U+1)/2) s.tokens).eraseDups.flatMap
            (fun d => powersFor popularBands d s.lower U)))
    else none)

theorem maskedChildren_sound (s : State) (cs : List State)
    (ok : maskedChildren s = some cs) (bad : Counterexample s) : ∃ t ∈ cs, Counterexample t := by
  have pred : choiceActiveAt isComposite s.lower (cutoff s)
      (abundanceFloor (2^s.exponent) (9*s.budget)) = choiceActive isComposite s :=
    funext (choiceActiveAt_eq isComposite s)
  have fit : boundedDivisorFit (cutoff s) = fun d => decide (d ≤ (cutoff s+1)/2) :=
    funext (boundedDivisorFit_iff (cutoff s))
  apply fastChildren_sound s cs _ bad
  simpa only [maskedChildren, coveredChildren, forceChildNat_eq, pred, truncatedDivisors_eq,
    divisorPowers, fit, stepGate] using ok

end FleetCertificate.PowerBands
