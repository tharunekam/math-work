module

public import W51MassPart00
public import W51MassPart01
public import W51MassPart02
public import W51MassPart03
public import W51MassPart04
public import W51MassPart05
public import W51MassPart06
public import W51MassPart07

@[expose] public section

namespace W51.MassWindow

open Ruliology.CellularAutomata.Rule30MassCounterexamples (cut ether)
open Ruliology.CellularAutomata.Rule30MassCounterexamples.Suffix
open Ruliology.CellularAutomata.Rule30PeriodTwoMass (tr cnt wt gstep GWord MassFloor)

private theorem prefix0_2 : walk 42 49152 0 131072 = 2459074693931 := by
  have split := walk_add 42 24576 24576 0 131072
  rw [segment0, segment1] at split
  exact split

private theorem prefix2_4 : walk 42 49152 49152 2459074693931 = 3691047846191 := by
  have split := walk_add 42 24576 24576 49152 2459074693931
  rw [segment2, segment3] at split
  exact split

private theorem prefix0_4 : walk 42 98304 0 131072 = 3691047846191 := by
  have split := walk_add 42 49152 49152 0 131072
  rw [prefix0_2, prefix2_4] at split
  exact split

private theorem prefix4_6 : walk 42 49152 98304 3691047846191 = 1773089790293 := by
  have split := walk_add 42 24576 24576 98304 3691047846191
  rw [segment4, segment5] at split
  exact split

private theorem prefix6_8 : walk 42 43006 147456 1773089790293 = 2917378752854 := by
  have split := walk_add 42 24576 18430 147456 1773089790293
  rw [segment6, segment7] at split
  exact split

private theorem prefix4_8 : walk 42 92158 98304 3691047846191 = 2917378752854 := by
  have split := walk_add 42 49152 43006 98304 3691047846191
  rw [prefix4_6, prefix6_8] at split
  exact split

private theorem packed : walk 42 190462 0 131072 = 2917378752854 := by
  have split := walk_add 42 98304 92158 0 131072
  rw [prefix0_4, prefix4_8] at split
  exact split

/-- Actual low 58 bits of the row sixteen steps before the clean comb ends. -/
private def physicalSample : Nat := 191193333947049558

private theorem lower_sample (d : Nat) (h : d<16) :
    physicalSample.testBit d = ether (cut 27211-16) d := by
  revert d
  decide +kernel

private theorem higher_sample (j : Nat) (h : j<42) :
    physicalSample.testBit (16+j) = lanes (2^17) (cut 27211-16) (j+2) := by
  have good := walk_from_seed 42 (2^17) 190462
  change Good 42 (2^17) 190462 (walk 42 190462 0 131072) at good
  rw [packed] at good
  rw [show physicalSample = join 16 9814 2917378752854 by decide +kernel, join_high]
  exact good j h

theorem finite_word : GWord (tr (row 27211 (2^17))) 190519 := by
  apply gword_of_strip_sample 27211 (2^17) 41 physicalSample (by decide) lower_sample
    (fun j hj => higher_sample j (by omega))
  decide +kernel

theorem fails_next : gstep (tr (row 27211 (2^17))) 190519 = false := by
  have h := gtest_of_strip_sample 27211 (2^17) 42 physicalSample (by decide)
    lower_sample higher_sample 41 (by decide)
  exact h.trans (by decide +kernel)

/-- The same physical seed gives consecutive even and odd G words with
excess twenty and twenty-one, at arbitrarily late horizons. -/
theorem arbitrarily_late_adjacent (M : Nat) :
    ∃ m Y, M ≤ 2*m ∧ Y < 2^(2*m) ∧ GWord (tr Y) (2*m+1) ∧
      2*m = 7*wt (2*m) Y+20 ∧ 2*m+1 = 7*wt (2*m+1) Y+21 := by
  let n := 27211 + M * jump 41
  have hn : 0<n := by dsimp [n]; omega
  have hj : jump 41 = 17592186044416 := by decide +kernel
  have base : GWord (tr (row 27211 (2^17))) (cut 27211+41) := finite_word
  have word := (suffix_word_multiples 27211 (2^17) 41 M (by decide)).2 base
  have fit := (suffix_fits n (2^17) 40 hn).2 (by decide)
  have wc40 : cnt (2^17 : Nat).testBit 40=1 := by decide +kernel
  have wc41 : cnt (2^17 : Nat).testBit 41=1 := by decide +kernel
  have even : 2*((cut n+40)/2) = cut n+40 := by
    dsimp [cut,n]; rw [hj]; omega
  refine ⟨(cut n+40)/2, row n (2^17), ?_⟩
  rw [even]
  refine ⟨?_, fit, word, ?_, ?_⟩
  · dsimp [cut,n]; rw [hj]; omega
  · rw [suffix_weight n _ _ hn,wc40]
    unfold cut; omega
  · change cut n+41 = 7*wt (cut n+41) (row n (2^17))+21
    rw [suffix_weight n _ _ hn,wc41]
    unfold cut; omega

/-- Every slope-seven mass floor needs an additive constant of at least 21. -/
theorem necessary_parameters (q d : Nat) (h : MassFloor q d) :
    7≤q ∧ (q=7 → 21≤d) := by
  refine ⟨(necessary_mass_floor_parameters q d h).1, ?_⟩
  intro coeff
  subst q
  obtain ⟨m, Y, _, fit, word, _, excess⟩ := arbitrarily_late_adjacent 0
  have fits : Y<2^(2*m+1) :=
    Nat.lt_of_lt_of_le fit (Nat.pow_le_pow_right (by decide) (by omega))
  have bound := h (2*m+1) Y fits word
  omega

#print axioms finite_word
#print axioms fails_next
#print axioms arbitrarily_late_adjacent
#print axioms necessary_parameters

end W51.MassWindow
