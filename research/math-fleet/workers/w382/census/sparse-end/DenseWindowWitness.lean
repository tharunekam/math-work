import PackedFree

namespace Erdos142Interval90.DenseWindowWitness
open FourTermInterval FourTermInterval.Extrema
set_option maxRecDepth 32768

/-- A gap of six sites permits 18 points in 33 and 20 points in the following 45. -/
theorem gap_six : ∃ s : Nat → Bool, Free s 90 ∧ count s 6 33 = 18 ∧ count s 45 45 = 20 :=
  ⟨(1068098748889098404805429056 : Nat).testBit, PackedFree.sound 90 1068098748889098404805429056 (by decide +kernel),
    by decide +kernel, by decide +kernel⟩
#print axioms gap_six

theorem adjacent_seventeen : ∃ s : Nat → Bool, Free s 90 ∧ count s 12 33 = 18 ∧ count s 45 45 = 17 :=
  ⟨(570846415132659549606408192 : Nat).testBit, PackedFree.sound 90 570846415132659549606408192 (by decide +kernel),
    by decide +kernel, by decide +kernel⟩
#print axioms adjacent_seventeen

theorem sparse_witness_0 : ∃ s : Nat → Bool, Free s 90 ∧ mask s 0 45 = 30169697579521 ∧
    count s 0 12 = 2 ∧ count s 0 45 = 21 ∧ count s 45 45 = 15 ∧ count s 0 90 = 36 :=
  ⟨(806459509756906336669102593 : Nat).testBit, PackedFree.sound 90 806459509756906336669102593 (by decide +kernel),
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
#print axioms sparse_witness_0

theorem sparse_witness_1 : ∃ s : Nat → Bool, Free s 90 ∧ mask s 0 45 = 32677034834176 ∧
    count s 0 12 = 2 ∧ count s 0 45 = 21 ∧ count s 45 45 = 15 ∧ count s 0 90 = 36 :=
  ⟨(787546238302203140975212800 : Nat).testBit, PackedFree.sound 90 787546238302203140975212800 (by decide +kernel),
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
#print axioms sparse_witness_1

end Erdos142Interval90.DenseWindowWitness
