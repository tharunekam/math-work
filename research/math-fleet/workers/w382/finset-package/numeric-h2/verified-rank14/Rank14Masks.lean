import H2Geometry

namespace OMA.Erdos142P22.Erdos142Interval90.Rank14Masks

open OMA.Erdos142P22.FourTermInterval
open OMA.Erdos142P22.FourTermInterval.Extrema
open OMA.Erdos142P22.Erdos142Interval90.TruthColumns

def words : List Nat :=
  [6003255, 6003259, 7033703, 7220461, 7452855, 7461431,
   7562603, 7576119, 7744743, 7744749, 7744967, 7769799]

private def support : List Nat → Nat
  | [] => 0
  | x :: xs => 2^x ||| support xs

private theorem mem_of_bit {xs : List Nat} {w : Nat}
    (h : (support xs).testBit w = true) : w ∈ xs := by
  induction xs with
  | nil => simp [support] at h
  | cons x xs ih =>
    simp only [support, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow,
      decide_eq_true_eq] at h
    rcases h with equal | rest
    · exact List.mem_cons.mpr (Or.inl (by omega))
    · exact List.mem_cons.mpr (Or.inr (ih rest))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem bit_table : validMasks 23 14 = support words := by decide +kernel

theorem exhaustive {s : Nat → Bool} (free : Free s 23) (size : count s 0 23 = 14) :
    mask s 0 23 ∈ words := by
  have valid := valid_member free size
  rw [bit_table] at valid
  exact mem_of_bit valid

#print axioms exhaustive

end OMA.Erdos142P22.Erdos142Interval90.Rank14Masks
