module
public import Std

@[expose] public section
namespace W844.PrefixPlaneSums

/-- Number of set bits below the strict cutoff. -/
def rank (mask : Nat) : Nat → Nat
  | 0 => 0
  | width + 1 => rank mask width + (mask.testBit width).toNat

/-- Add the selected lanes to a binary counter represented by bit planes. -/
def bump (bits : Nat) : List Nat → List Nat
  | [] => if bits = 0 then [] else [bits]
  | plane :: rest =>
    if bits = 0 then plane :: rest
    else (bits ^^^ plane) :: bump (bits &&& plane) rest

def value (count : Nat → Nat) : List Nat → Nat
  | [] => 0
  | plane :: rest => count plane + 2 * value count rest

theorem rank_zero (width : Nat) : rank 0 width = 0 := by
  induction width with
  | zero => rfl
  | succ k ih => simp [rank, ih]

theorem carry_identity (mask a b width : Nat) :
    rank (mask &&& (a ^^^ b)) width + 2 * rank (mask &&& (a &&& b)) width =
      rank (mask &&& a) width + rank (mask &&& b) width := by
  induction width with
  | zero => rfl
  | succ k ih =>
    simp only [rank, Nat.testBit_and, Nat.testBit_xor]
    cases ha : a.testBit k <;> cases hb : b.testBit k <;> cases hm : mask.testBit k <;>
      simp [ha, hb, hm] <;> omega

theorem bump_correct (mask width : Nat) (planes : List Nat) (bits : Nat) :
    value (fun p => rank (mask &&& p) width) (bump bits planes) =
      rank (mask &&& bits) width + value (fun p => rank (mask &&& p) width) planes := by
  induction planes generalizing bits with
  | nil =>
    by_cases h : bits = 0
    · simp [h, value, bump, rank_zero]
    · simp [h, value, bump]
  | cons plane rest ih =>
    by_cases h : bits = 0
    · simp [h, value, bump, rank_zero]
    · simp only [bump, if_neg h, value, ih]
      have carry := carry_identity mask bits plane width
      omega

def planes (stops : List Nat) : List Nat :=
  stops.foldr (fun q rest => bump (2^q - 1) rest) []

theorem truncated (mask width cutoff : Nat) :
    rank (mask &&& (2^cutoff-1)) width = rank mask (min width cutoff) := by
  induction width with
  | zero => rfl
  | succ k ih =>
    change rank (mask &&& (2^cutoff-1)) k +
      ((mask &&& (2^cutoff-1)).testBit k).toNat = _
    rw [ih, Nat.testBit_and, Nat.testBit_two_pow_sub_one]
    by_cases h : k < cutoff
    · have a : min k cutoff = k := Nat.min_eq_left (by omega)
      have b : min (k+1) cutoff = k+1 := Nat.min_eq_left (by omega)
      simp [a, b, h, rank]
    · have a : min k cutoff = cutoff := Nat.min_eq_right (by omega)
      have b : min (k+1) cutoff = cutoff := Nat.min_eq_right (by omega)
      simp [a, b, h]

theorem prefix_sum (mask width : Nat) (stops : List Nat) :
    value (fun p => rank (mask &&& p) width) (planes stops) =
      (stops.map (fun q => rank mask (min width q))).sum := by
  induction stops with
  | nil => rfl
  | cons q rest ih =>
    change value _ (bump (2^q-1) (planes rest)) = _
    rw [bump_correct, ih, truncated]
    rfl

end W844.PrefixPlaneSums
#print axioms W844.PrefixPlaneSums.carry_identity
#print axioms W844.PrefixPlaneSums.prefix_sum
