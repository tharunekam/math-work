module

public import TwoDimensionalExterior
public import CompressionIdentity

public section

namespace Erdos552.ExteriorCompression

private theorem gap_cast (x y : Nat) : ((gap x y : Nat) : Int)^2 = ((x:Int)-y)^2 := by
  unfold gap
  by_cases h : y≤x
  · have hz : y-x=0 := by omega
    rw [hz,Nat.add_zero,Int.ofNat_sub h]
  · have hy : x≤y := by omega
    have hz : x-y=0 := by omega
    rw [hz,Nat.zero_add,Int.ofNat_sub hy]
    grind only

/-- A sign-free version of completing the square for natural-valued
inputs obtained by clearing the Gram compression denominators. -/
theorem squared_compression_nat (x t b h : Nat)
    (bound : (gap x t)^2+b^2*h≤b^2*x) :
    (gap (2*x) (b^2+2*t))^2+4*b^2*h≤b^2*(b^2+4*t) := by
  have old := Int.ofNat_le.mpr bound
  rw [Int.natCast_add,Int.natCast_pow,gap_cast] at old
  simp only [Int.natCast_mul,Int.natCast_pow] at old
  apply Int.ofNat_le.mp
  rw [Int.natCast_add,Int.natCast_pow,gap_cast]
  simp only [Int.natCast_add,Int.natCast_mul,Int.natCast_pow]
  exact squared_compression old

/-- The integer-cleared Frobenius inequality on the two-dimensional exterior
space implies exactly the interval inequality used by the finite certificate. -/
theorem compression_from_frobenius (q p s m e : Nat)
    (bound : (gap (m*(lam q p)^2) (16*p*(u q p+b q p s)))^2 +
        (b q p s)^2*(e*(lam q p)^2+(u q p)^2+8*p*(b q p s)) ≤
        (b q p s)^2*(m*(lam q p)^2)) :
    (gap (weight q p*m) (center q p s))^2+neg q p s e ≤ pos q p s := by
  have result := squared_compression_nat _ _ _ _ bound
  let L := lam q p
  let a := u q p
  let B := b q p s
  change (gap (2*L^2*m) (B^2+32*p*(a+B)))^2+B^2*(4*e*L^2+4*a^2+32*p*B) ≤
    B^2*(B^2+64*p*(a+B))
  change (gap (2*(m*L^2)) (B^2+2*(16*p*(a+B))))^2+
    4*B^2*(e*L^2+a^2+8*p*B) ≤ B^2*(B^2+4*(16*p*(a+B))) at result
  have h₁ : 2*(m*L^2)=2*L^2*m := by grind only
  have h₂ : 2*(16*p*(a+B))=32*p*(a+B) := by grind only
  have h₃ : 4*B^2*(e*L^2+a^2+8*p*B)=B^2*(4*e*L^2+4*a^2+32*p*B) := by grind only
  have h₄ : 4*(16*p*(a+B))=64*p*(a+B) := by grind only
  rwa [h₁,h₂,h₃,h₄] at result

end Erdos552.ExteriorCompression

#print axioms Erdos552.ExteriorCompression.compression_from_frobenius
