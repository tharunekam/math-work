module

public import W51TwoSegment00
public import W51TwoSegment01
public import W51TwoSegment02
public import W51TwoSegment03
public import W51TwoSegment04
public import W51TwoSegment05
public import W51TwoSegment06
public import W51TwoSegment07
public import W51TwoSegment08
public import W51TwoSegment09
public import W51TwoSegment10
public import W51TwoSegment11
public import W51TwoSegment12
public import W51TwoSegment13
public import W51TwoSegment14
public import W51TwoSegment15
public import W51TwoSegment16
public import W51TwoSegment17
public import W51TwoSegment18
public import W51TwoSegment19
public import W51TwoSegment20
public import W51TwoSegment21
public import W51TwoSegment22
public import W51TwoSegment23
public import W51TwoSegment24
public import W51TwoSegment25
public import W51TwoSegment26
public import W51TwoSegment27
public import W51TwoSegment28
public import W51TwoSegment29

@[expose] public section
namespace W51.TwoSpike

open Ruliology.CellularAutomata.Rule30MassCounterexamples (cut)
open Ruliology.CellularAutomata.Rule30MassCounterexamples.Suffix
  (row jump suffix_word_multiples suffix_weight suffix_fits necessary_mass_floor_parameters)
open Ruliology.CellularAutomata.Rule30PeriodTwoMass (tr cnt wt gstep GWord MassFloor)
open Ruliology.CellularAutomata.Rule30SevenSpacedSpike.SevenSpacedCutoffs
  (strip join window localG FirstFailure firstG_of_local)
open Ruliology.CellularAutomata.Rule30SevenSpacedSpike.SevenSpikeGReplay
  (drive drive_strip drive_shift)

set_option maxRecDepth 160000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def supplement : Nat := 2^9 + 2^27

private theorem sample_state : strip supplement 60 54474286 = 2747797745898234008 := by
  have start : strip supplement 60 0 = 536872960 := by decide +kernel
  have h0 := segment00 supplement start
  have h1 := segment01 supplement h0
  have h2 := segment02 supplement h1
  have h3 := segment03 supplement h2
  have h4 := segment04 supplement h3
  have h5 := segment05 supplement h4
  have h6 := segment06 supplement h5
  have h7 := segment07 supplement h6
  have h8 := segment08 supplement h7
  have h9 := segment09 supplement h8
  have h10 := segment10 supplement h9
  have h11 := segment11 supplement h10
  have h12 := segment12 supplement h11
  have h13 := segment13 supplement h12
  have h14 := segment14 supplement h13
  have h15 := segment15 supplement h14
  have h16 := segment16 supplement h15
  have h17 := segment17 supplement h16
  have h18 := segment18 supplement h17
  have h19 := segment19 supplement h18
  have h20 := segment20 supplement h19
  have h21 := segment21 supplement h20
  have h22 := segment22 supplement h21
  have h23 := segment23 supplement h22
  have h24 := segment24 supplement h23
  have h25 := segment25 supplement h24
  have h26 := segment26 supplement h25
  have h27 := segment27 supplement h26
  have h28 := segment28 supplement h27
  have h29 := segment29 supplement h28
  have final := drive_strip 60 supplement 54462464 11822
  rw [h29] at final
  have shift := drive_shift 60 1510190462927898624 0 11822 54462464 (by decide)
  rw [Nat.add_zero] at shift
  exact final.symm.trans (shift.trans (by decide +kernel))

private theorem sample : window 7782043 supplement 60 = 45019918268796665996886 := by
  have endpoint : strip supplement 60 (join 7782043) = 2747797745898234008 := sample_state
  unfold window
  rw [endpoint]
  decide +kernel

theorem first_failure : FirstFailure (gstep (tr (row 7782043 supplement))) 54474360 := by
  apply firstG_of_local 7782043 supplement 60 58 (by decide) (by decide)
  rw [sample]
  constructor
  · decide +kernel
  · intro i hi
    revert i
    decide +kernel

/-- Arbitrarily late adjacent horizons attain odd excess 30 and even excess 31. -/
theorem arbitrarily_late_adjacent (M : Nat) :
    ∃ m Y, M≤2*m+1 ∧ Y<2^(2*m+1) ∧ GWord (tr Y) (2*m+2) ∧
      2*m+1 = 7*wt (2*m+1) Y+30 ∧ 2*m+2 = 7*wt (2*m+2) Y+31 := by
  let n := 7782043+M*jump 58
  have hn : 0<n := by dsimp [n]; omega
  have hj : jump 58 = 2305843009213693952 := by decide +kernel
  have base : GWord (tr (row 7782043 supplement)) (cut 7782043+58) := first_failure.2
  have word := (suffix_word_multiples 7782043 supplement 58 M (by decide)).2 base
  have fits := (suffix_fits n supplement 57 hn).2 (by decide)
  have wc57 : cnt supplement.testBit 57=2 := by decide +kernel
  have wc58 : cnt supplement.testBit 58=2 := by decide +kernel
  have even : 2*((cut n+56)/2)=cut n+56 := by dsimp [cut,n]; rw [hj]; omega
  refine ⟨(cut n+56)/2, row n supplement, ?_⟩
  rw [even]
  refine ⟨?_, fits, word, ?_, ?_⟩
  · dsimp [cut,n]; rw [hj]; omega
  · change cut n+57 = 7*wt (cut n+57) (row n supplement)+30
    rw [suffix_weight n _ _ hn, wc57]
    unfold cut; omega
  · change cut n+58 = 7*wt (cut n+58) (row n supplement)+31
    rw [suffix_weight n _ _ hn, wc58]
    unfold cut; omega

/-- Any valid slope-seven period-two mass bound needs intercept at least 31. -/
theorem necessary_intercept (d : Nat) (h : MassFloor 7 d) : 31≤d := by
  obtain ⟨m,Y,_,fit,word,_,excess⟩ := arbitrarily_late_adjacent 0
  have fits : Y<2^(2*m+2) :=
    Nat.lt_of_lt_of_le fit (Nat.pow_le_pow_right (by decide) (by omega))
  have bound := h (2*m+2) Y fits word
  omega

#print axioms first_failure
#print axioms arbitrarily_late_adjacent
#print axioms necessary_intercept
end W51.TwoSpike
