import W51Transfer
import W51SponsorTrapProduct

/-! Exact integer recurrences for the original and the pattern-constrained
gate word counts. A finite transfer identity on every state propagates by
linearity, so the recurrences determine all subsequent lengths. -/
namespace W51.SponsorTrapRecurrences

open Ruliology.CellularAutomata.Rule30GateTrap (trapDfaStep trapDfaWords)
open W51.Transfer (child advance paths terms Closed propagate)
open W51.SponsorTrapProduct (step words)

private theorem original_closed : Closed trapDfaStep 75 := by unfold Closed; decide +kernel
private theorem product_closed : Closed step 83 := by unfold Closed; decide +kernel

private theorem original_start : ∀ q : Fin 75,
    terms trapDfaStep 0 [25,12] q=terms trapDfaStep 0 [20,17,7] q := by decide +kernel

private theorem product_start : ∀ q : Fin 83,
    terms step 0 [38] q=terms step 0 [33,20,12,4] q := by decide +kernel

private theorem original_paths (n q : Nat) : paths trapDfaStep n q=(trapDfaWords q n).length := by
  induction n generalizing q with
  | zero => rfl
  | succ n ih =>
    simp only [paths,advance,trapDfaWords,List.length_append]
    congr 1 <;> cases e : trapDfaStep q _ <;> simp [child,e,ih]

private theorem product_paths (n q : Nat) : paths step n q=(words q n).length := by
  induction n generalizing q with
  | zero => rfl
  | succ n ih =>
    simp only [paths,advance,words,List.length_append]
    congr 1 <;> cases e : step q _ <;> simp [child,e,ih]

theorem original (q n : Nat) (hq : q<75) :
    (trapDfaWords q (n+25)).length+(trapDfaWords q (n+12)).length =
    (trapDfaWords q (n+20)).length+(trapDfaWords q (n+17)).length+(trapDfaWords q (n+7)).length := by
  have h := propagate _ 75 _ _ original_closed original_start n q hq
  simpa [terms,original_paths,Nat.add_assoc] using h

theorem constrained (q n : Nat) (hq : q<83) :
    (words q (n+38)).length = (words q (n+33)).length+
      (words q (n+20)).length+(words q (n+12)).length+(words q (n+4)).length := by
  have h := propagate _ 83 _ _ product_closed product_start n q hq
  simpa [terms,product_paths,Nat.add_assoc] using h

#print axioms original
#print axioms constrained
end W51.SponsorTrapRecurrences
