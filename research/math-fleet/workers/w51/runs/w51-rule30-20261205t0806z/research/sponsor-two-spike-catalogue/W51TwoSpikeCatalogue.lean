module

public import Ruliology.CellularAutomata.Rule30Certificates.SevenSpikeMassUpper
import all Ruliology.CellularAutomata.Rule30Certificates.SevenSpikeMassUpper

@[expose] public section
namespace W51.TwoSpikeCatalogue
open Ruliology.CellularAutomata.Rule30MassCounterexamples (cut)
open Ruliology.CellularAutomata.Rule30MassCounterexamples.Suffix (row suffix_fits suffix_weight)
open Ruliology.CellularAutomata.Rule30PeriodTwoMass (tr cnt wt gstep GWord)
open Ruliology.CellularAutomata.Rule30SevenSpacedSpike.SevenSpikeMassUpper
  (count_spike horizon_le)

def two (k l : Nat) := (2^k : Nat) ||| 2^l

private theorem cnt_union (a b : Nat → Bool) (apart : ∀ i, a i=true → b i=false) (w : Nat) :
    cnt (fun i => a i || b i) w = cnt a w+cnt b w := by
  induction w with
  | zero => rfl
  | succ w ih =>
    rw [cnt,cnt,cnt,ih]
    cases ha : a w <;> cases hb : b w <;> simp_all <;> omega

theorem weight_of_fits (n k l H : Nat) (positive : 0<n) (order : k<l)
    (fit : row n (two k l)<2^H) : wt H (row n (two k l))=n+4 := by
  have one : (two k l).testBit l=true := by simp [two,Nat.testBit_or,Nat.testBit_two_pow]
  have outer : cut n+l<H := by
    apply Nat.lt_of_not_ge
    intro small
    have fits' := Nat.lt_of_lt_of_le fit (Nat.pow_le_pow_right (by decide : 0<2) small)
    have impossible := (suffix_fits n (two k l) l positive).1 fits'
    have z := Nat.testBit_lt_two_pow impossible
    rw [one] at z
    contradiction
  let w := H-cut n
  have heq : H=cut n+w := by dsimp [w]; omega
  have kw : k<w := by omega
  have lw : l<w := by omega
  have separate (j : Nat) (bit : (2^k : Nat).testBit j=true) :
      (2^l : Nat).testBit j=false := by
    rw [Nat.testBit_two_pow] at bit ⊢
    have pos := of_decide_eq_true bit
    exact decide_eq_false (by omega)
  have bits : (two k l).testBit =
      (fun j => (2^k : Nat).testBit j || (2^l : Nat).testBit j) := by
    funext j; exact Nat.testBit_or _ _ _
  rw [heq,suffix_weight n _ _ positive,bits,cnt_union _ _ separate,
    count_spike k w,count_spike l w,if_pos kw,if_pos lw]
  omega

def CertifiedDeadlines : Prop :=
  ∀ n k l, 0<n → k<l → ∃ i, i≤63 ∧ (i=63 → n%2=1) ∧
    gstep (tr (row n (two k l))) (cut n+i)=false

theorem upper_bounds (complete : CertifiedDeadlines) (n k l H : Nat)
    (positive : 0<n) (order : k<l) (fits : row n (two k l)<2^H)
    (good : GWord (tr (row n (two k l))) H) :
    H≤7*wt H (row n (two k l))+36 ∧
    (H%2=0 → H≤7*wt H (row n (two k l))+35) := by
  obtain ⟨i,hi,phase,bad⟩ := complete n k l positive order
  have limit := horizon_le good bad
  rw [weight_of_fits n k l H positive order fits]
  unfold cut at limit
  constructor
  · omega
  · intro even
    by_cases top : i=63
    · have odd := phase top
      omega
    · omega

#print axioms weight_of_fits
#print axioms upper_bounds
end W51.TwoSpikeCatalogue
