module

public import W51PhaseReturn00
public import W51PhaseReturn01
public import W51PhaseReturn02
public import W51PhaseReturn03
public import W51PhaseReturn04
public import W51PhaseReturn05
public import W51PhaseReturn06
public import W51PhaseReturn07
public import W51PhaseReturn08
public import W51PhaseReturn09
public import W51PhaseReturn10
public import W51PhaseReturn11
public import W51PhaseReturn12
public import W51PhaseReturn13
public import W51PhaseReturn14
public import W51PhaseReturn15
public import W51PhaseReturn16
public import W51PhaseReturn17
public import W51PhaseReturn18
public import W51PhaseReturn19
public import W51PhaseReturn20
public import W51PhaseReturn21
public import W51PhaseReturn22
public import W51PhaseReturn23
public import W51PhaseReturn24

@[expose] public section
namespace W51.PhaseTransfer
open Ruliology.CellularAutomata.Rule30MassCounterexamples (cut)
open Ruliology.CellularAutomata.Rule30MassCounterexamples.Suffix
  (row jump suffix_word_multiples suffix_weight suffix_fits)
open Ruliology.CellularAutomata.Rule30PeriodTwoMass (tr cnt wt gstep GWord MassFloor)
open Ruliology.CellularAutomata.Rule30SevenSpacedSpike.SevenSpacedCutoffs
  (strip join window localG FirstFailure firstG_of_local)
open Ruliology.CellularAutomata.Rule30SevenSpacedSpike.SevenSpikeGReplay (drive drive_strip drive_shift)

set_option maxRecDepth 150000
set_option maxHeartbeats 0

def count35 : Nat := 73786976294837599899
def suffix35 : Nat := 2^9+2^27
def aux35 : Nat := 8417922884321835100

/-- A short forward orbit reaches the same normalized initial strip. -/
theorem auxiliary_return : strip aux35 63 4245976=strip suffix35 63 0 := by
  have start : strip aux35 63 0=33671691537287340400 := by decide +kernel
  have e0 := return00 aux35 start
  have e1 := return01 aux35 e0
  have e2 := return02 aux35 e1
  have e3 := return03 aux35 e2
  have e4 := return04 aux35 e3
  have e5 := return05 aux35 e4
  have e6 := return06 aux35 e5
  have e7 := return07 aux35 e6
  have e8 := return08 aux35 e7
  have e9 := return09 aux35 e8
  have e10 := return10 aux35 e9
  have e11 := return11 aux35 e10
  have e12 := return12 aux35 e11
  have e13 := return13 aux35 e12
  have e14 := return14 aux35 e13
  have e15 := return15 aux35 e14
  have e16 := return16 aux35 e15
  have e17 := return17 aux35 e16
  have e18 := return18 aux35 e17
  have e19 := return19 aux35 e18
  have e20 := return20 aux35 e19
  have e21 := return21 aux35 e20
  have e22 := return22 aux35 e21
  have e23 := return23 aux35 e22
  have e24 := return24 aux35 e23
  have endState := drive_strip 63 aux35 4245248 728
  rw [e24] at endState
  have shift := drive_shift 63 33934810734959124848 0 728 4245248 (by decide)
  rw [Nat.add_zero] at shift
  exact endState.symm.trans (shift.trans (by decide +kernel))

theorem physical_sample : window count35 suffix35 63=215025111652103893689942 := by
  have state := rotate_twice suffix35 aux35 63 4245976 (join count35) 6
    (by decide) auxiliary_return (by decide +kernel)
  unfold window
  rw [state]
  decide +kernel

theorem first_failure : FirstFailure (gstep (tr (row count35 suffix35))) 516508834063863199356 := by
  apply firstG_of_local count35 suffix35 63 62 (by decide) (by decide)
  rw [physical_sample]
  constructor
  · decide +kernel
  · intro i hi
    revert i
    decide +kernel

theorem arbitrarily_late (M : Nat) :
    ∃ m Y, M≤2*m+1 ∧ Y<2^(2*m+1) ∧ GWord (tr Y) (2*m+2) ∧
      2*m+1 = 7*wt (2*m+1) Y+34 ∧ 2*m+2 = 7*wt (2*m+2) Y+35 := by
  let n := count35+M*jump 62
  have hn : 0<n := by dsimp [n,count35]; omega
  have hj : jump 62 = 36893488147419103232 := by decide +kernel
  have base : GWord (tr (row count35 suffix35)) (cut count35+62) := first_failure.2
  have word := (suffix_word_multiples count35 suffix35 62 M (by decide)).2 base
  have fits := (suffix_fits n suffix35 61 hn).2 (by decide)
  have wc61 : cnt suffix35.testBit 61=2 := by decide +kernel
  have wc62 : cnt suffix35.testBit 62=2 := by decide +kernel
  have even : 2*((cut n+60)/2)=cut n+60 := by dsimp [cut,n,count35]; rw [hj]; omega
  refine ⟨(cut n+60)/2, row n suffix35, ?_⟩
  rw [even]
  refine ⟨?_, fits, word, ?_, ?_⟩
  · dsimp [cut,n,count35]; rw [hj]; omega
  · change cut n+61 = 7*wt (cut n+61) (row n suffix35)+34
    rw [suffix_weight n _ _ hn,wc61]
    unfold cut; omega
  · change cut n+62 = 7*wt (cut n+62) (row n suffix35)+35
    rw [suffix_weight n _ _ hn,wc62]
    unfold cut; omega

theorem necessary_intercept (d : Nat) (h : MassFloor 7 d) : 35≤d := by
  obtain ⟨m,Y,_,fit,word,_,endWeight⟩ := arbitrarily_late 0
  have hfit : Y<2^(2*m+2) :=
    Nat.lt_of_lt_of_le fit (Nat.pow_le_pow_right (by decide) (by omega))
  have bound := h (2*m+2) Y hfit word
  omega

#print axioms auxiliary_return
#print axioms physical_sample
#print axioms first_failure
#print axioms arbitrarily_late
#print axioms necessary_intercept
end W51.PhaseTransfer
