import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Tactic

/-!
# Two terminal forward ranks from existing A247824 anchors

The registered reductions already have exact prime counts at 94,085,731
and 590,237,761. The final forward queries for slopes 17 and 19 lie 307
and 229 integers below them. Both intervening intervals contain 16 primes.
The earlier exact counts are RankWheel94.first_anchor and
CompactRank590Wheel.exact_count from the corresponding upstream files.
-/

namespace W854.TerminalIntervals

def additionalPrimes (base : ℕ) : ℕ → ℕ
  | 0 => 0
  | t + 1 => additionalPrimes base t + if (base + t + 1).Prime then 1 else 0

theorem count_extend (base t : ℕ) :
    Nat.primeCounting (base + t) = Nat.primeCounting base + additionalPrimes base t := by
  induction t with
  | zero => simp [additionalPrimes]
  | succ t ih =>
    rw [Nat.add_succ, show Nat.primeCounting (base + t + 1) =
        Nat.primeCounting (base + t) + (if (base + t + 1).Prime then 1 else 0)
        from Nat.count_succ Nat.Prime (base + t + 1), ih]
    simp only [additionalPrimes, Nat.add_assoc]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem interval17 : additionalPrimes 94085424 307 = 16 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem interval19 : additionalPrimes 590237532 229 = 16 := by decide +kernel

theorem terminal17 (anchor : Nat.primeCounting 94085731 = 5439846) :
    Nat.primeCounting' 94085425 = 5439830 := by
  change Nat.primeCounting 94085424 = 5439830
  have extension := count_extend 94085424 307
  change Nat.primeCounting 94085731 = Nat.primeCounting 94085424 + additionalPrimes 94085424 307 at extension
  rw [anchor, interval17] at extension
  omega

theorem terminal19 (anchor : Nat.primeCounting 590237761 = 30841326) :
    Nat.primeCounting' 590237533 = 30841310 := by
  change Nat.primeCounting 590237532 = 30841310
  have extension := count_extend 590237532 229
  change Nat.primeCounting 590237761 = Nat.primeCounting 590237532 + additionalPrimes 590237532 229 at extension
  rw [anchor, interval19] at extension
  omega

#print axioms terminal17
#print axioms terminal19

end W854.TerminalIntervals
