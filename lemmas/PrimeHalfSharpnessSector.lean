import PrimeHalfSharpness

/-! The two sharpness seeds divide explicit odd halves of powers of 53 plus one. -/
namespace PrimeHalfSharpnessSector

open PrimeHalfSharpness (P1 P2)
open Repeated41Tail1913Certificates (powLoop powLoop_correct)

private theorem divides_half {p x : Nat} (h : x % (2*p) + 1 = 2*p) :
    p ∣ (x+1)/2 := by
  have decomp := Nat.mod_add_div x (2*p)
  rw [Nat.mul_assoc 2 p _] at decomp
  refine ⟨1 + x/(2*p), ?_⟩
  rw [Nat.mul_add, Nat.mul_one]
  omega

def DividesComponent (p e : Nat) : Prop := p ∣ (53^e+1)/2

private theorem from_modular_power {p e : Nat} (bound : e < 2^64)
    (result : powLoop (2*p) 53 64 e + 1 = 2*p) :
    DividesComponent p e := by
  apply divides_half
  rwa [← powLoop_correct (2*p) 53 64 e bound]

theorem sector1 : DividesComponent P1 (2^23 * 22289849757) :=
  @from_modular_power P1 (2^23 * 22289849757) (by decide) (by decide +kernel)

theorem sector2 : DividesComponent P2 (2^10 * 6216531615) :=
  @from_modular_power P2 (2^10 * 6216531615) (by decide) (by decide +kernel)

end PrimeHalfSharpnessSector
