import W51SponsorStripThreeWall
import W51SponsorStripCycleSensitivity

/-! Complete truth table of the published cyclic strip test for every
three-letter input and every choice of positive period multiplier. -/
namespace W51.SponsorStripThreeClassification

open Ruliology.CellularAutomata
open Rule30Jen Rule30StripCertificates Rule30LongRunTails
open W51.SponsorStripTorus W51.SponsorStripThreeWall W51.SponsorStripCycleSensitivity

private theorem constant_bits (a : Bool) (p i : Nat) : (List.replicate p a).getD i a = a := by
  induction p generalizing i with
  | zero => rfl
  | succ p ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih i

private def darkFree (p : Nat) : Background (List.replicate p false) where
  bit _ _ := false
  step _ _ := rfl
  period _ _ := rfl
  wall t _ := (constant_bits false p t).symm

private def alternating (i : Nat) := decide (i%2=1)

private theorem alternating_step (i : Nat) :
    alternating (i+1) = rule (alternating i) (alternating (i+1)) (alternating (i+2)) := by
  by_cases zero : i%2=0
  · simp [alternating,rule,zero,show (i+1)%2=1 by omega,show (i+2)%2=0 by omega]
  · simp [alternating,rule,show i%2=1 by omega,show (i+1)%2=0 by omega,show (i+2)%2=1 by omega]

private def checkerboard (p : Nat) : Background (List.replicate p false) where
  bit _ i := alternating i
  step _ i := alternating_step i
  period _ _ := rfl
  wall t _ := (constant_bits false p t).symm

/-- The all-white wall has two legal stationary right backgrounds.
They obstruct all positive powers at every width and warmup count. -/
theorem no_white_cycle_certificate (p n K m : Nat) (nonempty : 0<p) (positive : 0<K) :
    stripCert (repeatWord (List.replicate p false) (n+1)) K m = false := by
  exact two_backgrounds_all_powers (darkFree p) (checkerboard p) 0 (by simpa using nonempty)
    (constant_bits false p 0) (by decide) n K m positive

private theorem black_power (K n S : Nat) :
    tailOK K S (repeatWord [true,true,true] n) = true := by
  induction n generalizing S with
  | zero => rfl
  | succ n ih =>
    change tailOK K S (true::true::true::repeatWord [true,true,true] n) = true
    simp only [tailOK,Bool.true_or,Bool.true_and]
    exact ih _

/-- Over the eight three-letter words, only the all-black word passes.
This truth value is independent of the positive width, warmup count,
and positive multiple used for the stated period. -/
theorem three_letter_cyclic_test (a b c : Bool) (n K m : Nat) (positive : 0<K) :
    stripCert (repeatWord [a,b,c] (n+1)) K m = (a && b && c) := by
  cases a <;> cases b <;> cases c <;> first
    | exact no_white_cycle_certificate 3 n K m (by decide) positive
    | exact no_power_of_nonconstant_three _ _ _ (by decide) n K m positive
    | exact (stripCert_iff_cycle_tail K m _).mpr (black_power K (n+1) _)

#print axioms no_white_cycle_certificate
#print axioms three_letter_cyclic_test
end W51.SponsorStripThreeClassification
