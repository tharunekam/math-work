import Mathlib.Tactic

/-! An explicit family assignment for the set bits of a finite certificate.
The index selector may be any function. Coverage follows from the final zero
bitmap and local witness checks. -/

namespace Sierpinski.OwnerStream

/-- The lowest ten bits hold the next family ID. A zero bitmap ends the row.
Toggling a selected bit preserves all other bit positions. -/
def check (choose : ℕ → ℕ) (hit : ℕ → ℕ → Bool) : ℕ → ℕ → ℕ → Bool
  | 0, bits, _ => decide (bits = 0)
  | fuel+1, bits, stream =>
    if bits = 0 then true else
      let j := choose bits
      hit j (stream % 1024) &&
        check choose hit fuel (bits ^^^ (1 <<< j)) (stream >>> 10)

theorem covers {choose : ℕ → ℕ} {hit : ℕ → ℕ → Bool} {fuel bits stream j : ℕ}
    (ok : check choose hit fuel bits stream = true) (active : bits.testBit j = true) :
    ∃ owner, hit j owner = true := by
  induction fuel generalizing bits stream with
  | zero =>
    have empty : bits = 0 := of_decide_eq_true ok
    simp [empty] at active
  | succ fuel ih =>
    have live : bits ≠ 0 := by intro empty; simp [empty] at active
    rw [check,if_neg live,Bool.and_eq_true] at ok
    by_cases picked : j = choose bits
    · exact ⟨stream % 1024,by simpa only [picked] using ok.1⟩
    · have keep : (bits ^^^ (1 <<< choose bits)).testBit j = true := by
        simp only [Nat.testBit_xor,Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow,active,decide_eq_false picked.symm]
      exact ih ok.2 keep

/-- The check supplies any desired mathematical witness once a single tagged
hit can be decoded into that witness. -/
theorem sound {choose : ℕ → ℕ} {hit : ℕ → ℕ → Bool} {P : ℕ → Prop}
    (decode : ∀ j owner, hit j owner = true → P j)
    {fuel bits stream j : ℕ} (ok : check choose hit fuel bits stream = true)
    (active : bits.testBit j = true) : P j := by
  obtain ⟨owner,h⟩ := covers ok active
  exact decode j owner h

private def exampleIndex (v : ℕ) := if 8≤v then 3 else if 2≤v then 1 else 0

example : check exampleIndex (fun j tag => decide (j=tag)) 3 11 (3+1024) = true := by decide +kernel
example : check exampleIndex (fun j tag => decide (j=tag)) 3 11 (2+1024) = false := by decide +kernel
example : check exampleIndex (fun j tag => decide (j=tag)) 2 11 (3+1024) = false := by decide +kernel
example : check (fun _ => 0) (fun _ _ => true) 4 8 0 = false := by decide +kernel

end Sierpinski.OwnerStream

#print axioms Sierpinski.OwnerStream.covers
#print axioms Sierpinski.OwnerStream.sound
