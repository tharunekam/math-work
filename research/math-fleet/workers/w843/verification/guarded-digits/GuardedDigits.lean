prelude
import PackedRows
import Init.Data.Nat.Bitwise.Lemmas

namespace Fleet687.PackedRows

/-- Fill the lowest n radix-b digits with d. -/
def repeatedDigit (b d : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => d + b * repeatedDigit b d n

private theorem split_guard (k x t : Nat)
    (clear : x &&& (2^k + 2^(k+1) * t) = 0) :
    x % 2^(k+1) < 2^k ∧ (x / 2^(k+1)) &&& t = 0 := by
  have pos : 0 < 2^k := Nat.two_pow_pos k
  have room : 2^k < 2^(k+1) := by rw [Nat.pow_succ]; omega
  have marked : (2^k + 2^(k+1) * t).testBit k = true := by
    rw [Nat.add_comm, Nat.testBit_two_pow_mul_add t room, if_pos (Nat.lt_succ_self k),
      Nat.testBit_two_pow_self]
  have off := congrArg (fun z : Nat => z.testBit k) clear
  change (x &&& (2^k + 2^(k+1) * t)).testBit k = (0 : Nat).testBit k at off
  rw [Nat.testBit_and, marked, Bool.and_true, Nat.zero_testBit] at off
  have rem_off : (x % 2^(k+1)).testBit k = false := by
    rw [Nat.testBit_mod_two_pow, off, Bool.and_false]
  constructor
  · by_cases h : x % 2^(k+1) < 2^k
    · exact h
    · have yes := Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt (Nat.le_of_not_gt h)
          (Nat.mod_lt x (Nat.two_pow_pos (k+1)))
      rw [rem_off] at yes
      contradiction
  · have tail := congrArg (fun z : Nat => z / 2^(k+1)) clear
    change (x &&& (2^k + 2^(k+1) * t)) / 2^(k+1) = 0 / 2^(k+1) at tail
    rw [Nat.and_div_two_pow, Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),
      Nat.div_eq_of_lt room, Nat.zero_add, Nat.zero_div] at tail
    exact tail

/-- Each radix digit has a spare high bit. Adding the same bias to every digit turns a
    strict cap violation into a marked high bit, with the original mask excluding a carry. -/
def guardedDigits (k cap n x : Nat) : Bool :=
  let b := 2^(k+1)
  let h := 2^k
  let markers := repeatedDigit b h n
  decide (cap < h ∧ x &&& markers = 0 ∧
    (x + repeatedDigit b (h-1-cap) n) &&& markers = 0)

theorem bounded_of_guarded (k cap n x : Nat) (ok : guardedDigits k cap n x = true) :
    boundedDigits (2^(k+1)) cap n x = true := by
  let b := 2^(k+1)
  let h := 2^k
  let a := h-1-cap
  have pos : 0 < h := Nat.two_pow_pos k
  have bp : 0 < b := Nat.two_pow_pos (k+1)
  have twice : b = h+h := by dsimp only [b,h]; rw [Nat.pow_succ, Nat.mul_two]
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    obtain ⟨hc, raw, marked⟩ := of_decide_eq_true ok
    change cap < h at hc
    change x &&& (h + b * repeatedDigit b h n) = 0 at raw
    change (x + repeatedDigit b a (n+1)) &&& (h + b * repeatedDigit b h n) = 0 at marked
    obtain ⟨low, tail⟩ := split_guard k x (repeatedDigit b h n) raw
    obtain ⟨biased, rest⟩ := split_guard k (x + repeatedDigit b a (n+1)) (repeatedDigit b h n) marked
    change x % b < h at low
    change (x + repeatedDigit b a (n+1)) % b < h at biased
    change ((x + repeatedDigit b a (n+1)) / b) &&& repeatedDigit b h n = 0 at rest
    have fits : x % b + a < b := by dsimp only [a]; omega
    have split : x + repeatedDigit b a (n+1) =
        (x % b + a) + b * (x / b + repeatedDigit b a n) := by
      calc
        _ = (x % b + b * (x/b)) + (a + b * repeatedDigit b a n) :=
          congrArg (fun z => z + (a + b * repeatedDigit b a n)) (Nat.mod_add_div x b).symm
        _ = _ := by rw [Nat.mul_add]; omega
    rw [split, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt fits] at biased
    rw [split, Nat.add_mul_div_left _ _ bp, Nat.div_eq_of_lt fits, Nat.zero_add] at rest
    apply Bool.and_eq_true_iff.mpr
    constructor
    · apply decide_eq_true
      change x % b ≤ cap
      dsimp only [a] at biased
      omega
    · apply ih (x / b)
      exact decide_eq_true ⟨hc, tail, rest⟩

#print axioms bounded_of_guarded
end Fleet687.PackedRows
