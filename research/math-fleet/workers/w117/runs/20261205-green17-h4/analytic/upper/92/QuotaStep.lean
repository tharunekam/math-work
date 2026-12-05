import Quota92

namespace Green17Upper.Quota92

theorem walk_zero_jump (next : Nat → Nat → Bool) (n l b : Nat) :
    walk next n l b 0 = next (l<<<n) (b>>>n) := by
  induction n generalizing l b with
  | zero => simp [walk]
  | succ n ih =>
    rw [walk,ih,←Nat.shiftLeft_add,←Nat.shiftRight_add,Nat.add_comm 1 n]

theorem change_band (qs : List Nat) (q n l b : Nat)
    (h : walk (chain qs) 23 (l<<<n) (b>>>n) q=false) :
    walk (chain (q::qs)) n l b 0=false := by
  rw [walk_zero_jump]
  exact h

theorem split (qs : List Nat) (n l b k : Nat)
    (no : walk (chain qs) n (l<<<1) (b>>>1) (k+1)=false)
    (yes : walk (chain qs) n ((l<<<1)|||2) ((b|||l)>>>1) k=false) :
    walk (chain qs) (n+1) l b (k+1)=false := by
  rw [walk]
  simp [no,yes]

theorem skip (qs : List Nat) (n l b k : Nat) (blocked : b.testBit 0=true)
    (no : walk (chain qs) n (l<<<1) (b>>>1) (k+1)=false) :
    walk (chain qs) (n+1) l b (k+1)=false := by
  rw [walk]
  simp [no,blocked]

end Green17Upper.Quota92
