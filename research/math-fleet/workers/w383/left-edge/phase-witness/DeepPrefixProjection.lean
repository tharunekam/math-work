import DeepPrefixCore

namespace Rule30DeepPrefix
open Rule30Packed

/-- Reduction modulo a power of two commutes with every future left-edge update. -/
theorem next_mod (x W : Nat) :
    next (x % 2^W) % 2^W=next x % 2^W := by
  simp only [next,Nat.xor_mod_two_pow,Nat.or_mod_two_pow,Nat.mod_two_pow_shiftLeft_mod_two_pow,
    Nat.mod_mod]

theorem bounded_mod (W : Nat) (pos : 0<W) (t : Nat) :
    bounded W t=packed t % 2^W := by
  induction t with
  | zero =>
    change 1=1 % 2^W
    rw [Nat.mod_eq_of_lt (Nat.one_lt_two_pow (by omega))]
  | succ t ih =>
    change iterate W (t+1) 1=next (packed t) % 2^W
    rw [iterate_add W t 1 1]
    change next (bounded W t) % 2^W=next (packed t) % 2^W
    rw [ih,next_mod]

/-- A certified low bit of the bounded register is the actual moving-edge lattice cell. -/
theorem bounded_site (x : Nat → Int → Bool) (seed : ∀i,x 0 i=decide (i=0))
    (rule : ∀t i,x (t+1) i=(x t (i-1) ^^ (x t i || x t (i+1)))) (W t i : Nat) (hi : i<W) :
    (bounded W t).testBit i=x t ((i:Int)-(t:Int)) := by
  have obs := orbit_correct x seed rule t ((i:Int)-(t:Int))
  rw [show (i:Int)-(t:Int)+(t:Int)=(i:Int) by omega] at obs
  rw [bounded_mod W (by omega) t,Nat.testBit_mod_two_pow]
  simpa [read,hi] using obs

end Rule30DeepPrefix
#print axioms Rule30DeepPrefix.next_mod
#print axioms Rule30DeepPrefix.bounded_mod
#print axioms Rule30DeepPrefix.bounded_site
