import FastUpper

namespace Green17Upper.Fast
theorem join (n left blocked k : Nat)
    (s : go n (left <<< 1) (blocked >>> 1) (k+1) = false)
    (t : go n ((left <<< 1) ||| 2) ((blocked ||| left) >>> 1) k = false) :
    go (n+1) left blocked (k+1) = false := by
  rw [go]
  simp [s,t]

theorem blockedSkip (n left blocked k : Nat) (bit : blocked.testBit 0 = true)
    (s : go n (left <<< 1) (blocked >>> 1) (k+1) = false) :
    go (n+1) left blocked (k+1) = false := by
  rw [go]
  simp [s,bit]
end Green17Upper.Fast
