import TruthSelections

namespace Erdos142Interval90.ParityGather
open FourTermInterval.Extrema Erdos142Interval90.TruthColumns

private def chunk (w : Nat) : Nat := mask (fun i => w.testBit (2*i)) 0 4
private def table := Array.ofFn (fun i : Fin 256 => chunk i.val)
private def low (w : Nat) : Nat := table[w%256]?.getD 0

private theorem low_eq (w : Nat) : low w = chunk (w%256) := by
  simp [low,table,Array.getElem?_ofFn,Nat.mod_lt w (by decide : 0 < 256)]

private theorem low_at (w i : Nat) (inside : i < 4) : (low w).testBit i = w.testBit (2*i) := by
  rw [low_eq,chunk,mask_testBit _ _ _ _ inside]
  change ((w%2^8).testBit (2*i)) = w.testBit (2*i)
  simp [Nat.testBit_mod_two_pow,show 2*i<8 by omega]

private theorem low_lt (w : Nat) : low w < 2^4 := by
  rw [low_eq]
  exact mask_bounded _ _ _

/-- Each lookup extracts four even-offset bits from eight consecutive physical sites. -/
def gather : Nat → Nat → Nat
  | 0,_ => 0
  | k+1,w => low w ||| (gather k (w >>> 8) <<< 4)

theorem gather_at (k w i : Nat) (room : i < 4*k) :
    (gather k w).testBit i = w.testBit (2*i) := by
  induction k generalizing w i with
  | zero => omega
  | succ k ih =>
    simp only [gather,Nat.testBit_or,Nat.testBit_shiftLeft]
    by_cases first : i < 4
    · have tooSmall : ¬ i ≥ 4 := by omega
      simp [tooSmall,low_at w i first]
    · have enough : 4 ≤ i := by omega
      have off := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (low_lt w)
        (Nat.pow_le_pow_right Nat.zero_lt_two enough))
      simp only [off,Bool.false_or,decide_eq_true enough,Bool.true_and]
      rw [ih _ (i-4) (by omega),Nat.testBit_shiftRight]
      congr 1
      omega

def residue (board b start n : Nat) := gather 6 (board >>> (2*start+b)) % 2^n

theorem residue_eq (board b start n : Nat) (room : n ≤ 24) :
    residue board b start n = mask (fun j => board.testBit (2*j+b)) start n := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases inside : i<n
  · simp only [residue,Nat.testBit_mod_two_pow,decide_eq_true inside,Bool.true_and,
      gather_at 6 _ i (by omega),Nat.testBit_shiftRight,mask_testBit _ _ _ _ inside]
    congr 1
    omega
  · have outside : ¬i<n := inside
    have low : (mask (fun j => board.testBit (2*j+b)) start n).testBit i = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (mask_bounded _ _ _)
      (Nat.pow_le_pow_right Nat.zero_lt_two (show n≤i by omega)))
    simp [residue,Nat.testBit_mod_two_pow,low,outside]

end Erdos142Interval90.ParityGather
