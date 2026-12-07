module
prelude
public import QuartetCore
@[expose] public section
namespace SunA154258.ResidueBias
open SunA154258.HardRectangle SunA154258.QuartetCore

/-- Period 24 preserves both parity and the residue modulo three. -/
theorem period_six (s : Nat) :
    fastFib (s+24)%6 = fastFib s%6 ∧
    fastFib (s+1+24)%6 = fastFib (s+1)%6 := by
  induction s with
  | zero => decide +kernel
  | succ s ih =>
    refine ⟨ih.2, ?_⟩
    calc
      fastFib (s+1+1+24)%6 = fastFib ((s+24)+2)%6 := by
        rw [show s+1+1+24=s+24+2 by omega]
      _ = (fastFib (s+24)%6 + fastFib (s+24+1)%6)%6 := by
        rw [fstep, Nat.add_mod]
      _ = (fastFib s%6 + fastFib (s+1)%6)%6 := by
        rw [ih.1, show s+24+1=s+1+24 by omega, ih.2]
      _ = (fastFib s + fastFib (s+1))%6 := (Nat.add_mod _ _ _).symm
      _ = fastFib (s+1+1)%6 := by rw [fstep s]

noncomputable def shiftResidues : List Nat :=
  let residues := (List.range 24).map (fun i => fastFib i % 6)
  residues.flatMap fun f =>
    (residues.filter fun g => f % 2 == 1 || g % 2 == 1).map fun g => (f+g*g)%3

noncomputable def frequency (b : Nat) : Nat :=
  (shiftResidues.filter fun h => h == b).length

theorem shift_histogram :
    frequency 0 = 176 ∧ frequency 1 = 144 ∧ frequency 2 = 192 := by
  decide +kernel

noncomputable def unitCount (a : Nat) : Nat :=
  frequency ((a+2)%3) + frequency ((a+1)%3)

noncomputable def squareCount (a : Nat) : Nat :=
  frequency ((a+2)%3) + frequency ((a+2)%3)

theorem prime_and_square_histograms :
    [unitCount 0, unitCount 1, unitCount 2] = [336,368,320] ∧
    [squareCount 0, squareCount 1, squareCount 2] = [384,352,288] := by
  decide +kernel

#print axioms period_six
#print axioms shift_histogram
#print axioms prime_and_square_histograms
end SunA154258.ResidueBias
