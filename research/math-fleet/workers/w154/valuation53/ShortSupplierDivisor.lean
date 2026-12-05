import Init

/-! A Fermat divisor of a proposed parent of 4^F-3. The even power
encodes D dividing F, and the odd power encodes the binary part D of e+1. -/
namespace ShortSupplierDivisor

private theorem even_remainder (z : Int) (n : Nat) :
    ∃ u : Int, z^(2*n) = (z+1)*u+1 := by
  induction n with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
    obtain ⟨u,hu⟩ := ih
    refine ⟨z*z*u+z-1, ?_⟩
    rw [show 2*(n+1)=2*n+2 by omega, Int.pow_add]
    grind

/-- A common base at the even and odd exponents gives a divisor of the full
candidate. No primality assumption on z+1 is required. -/
theorem common_divisor (z scale : Int) (i j : Nat)
    (link : 2*scale = z^(2*j+1)) :
    z+1 ∣ scale*(z^(2*i)-3)-1 := by
  obtain ⟨u,hu⟩ := even_remainder z i
  obtain ⟨w,hw⟩ := even_remainder z j
  rw [Int.pow_succ] at link
  exact ⟨scale*u-(z*w+1), by grind⟩

/-- For F=D*b and e+1 an odd multiple of D, the proposed dyadic parent of
4^F-3 is divisible by 2^D+1. -/
theorem at_binary_rank (D b k e : Nat) (rank : e+1=D*(2*k+1)) :
    ((2:Int)^D+1) ∣ (2:Int)^e*((4:Int)^(D*b)-3)-1 := by
  have link : 2*(2:Int)^e = ((2:Int)^D)^(2*k+1) := by
    rw [← Int.pow_mul, ← rank, Int.pow_succ']
  have scale : ((2:Int)^D)^(2*b) = (4:Int)^(D*b) := by
    calc
      _ = (2:Int)^(D*(2*b)) := Int.pow_mul.symm
      _ = (2:Int)^(2*(D*b)) := by rw [Nat.mul_left_comm D 2 b]
      _ = ((2:Int)^2)^(D*b) := Int.pow_mul
      _ = _ := rfl
  have result := common_divisor ((2:Int)^D) ((2:Int)^e) b k link
  rwa [scale] at result

end ShortSupplierDivisor
