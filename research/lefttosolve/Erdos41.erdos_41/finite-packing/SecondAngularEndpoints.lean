module
prelude
public import SecondAngularPolynomial

@[expose] public section
namespace Erdos41.SecondAngularEndpoints
open GeometricPowerMoment SignedCellSequence SecondAngularOffset SecondAngularPolynomial GeometricCellOrientation

def low (a b z k l : Nat) := l*(z*(b^k-a^k))≤(z-1)*b^k
def high (a b k u : Nat) := b^k≤u*(b^k-a^k)

theorem sandwich (a b M k z l u : Nat) (ab : a<b) (kp : 0<k) (k9 : k≤9)
    (zp : 0<z) (tail : z*a^(M+1)≤b^(M+1)) (lo : low a b z k l) (hi : high a b k u) :
    l*b^(9*M)≤total (atom a b M k) (M+1) ∧ total (atom a b M k) (M+1)≤u*b^(9*M) := by
  let G := b^k-a^k
  let X := b^(9*M)
  let S := total (atom a b M k) (M+1)
  have gp : 0<G := by
    have t := Nat.pow_lt_pow_left ab (Nat.ne_of_gt kp)
    dsimp only [G]; omega
  obtain ⟨upper,lower⟩ := endpoints a b M k z (Nat.le_of_lt ab) kp k9 zp tail
  change G*S≤b^k*X at upper
  change (z-1)*(b^k*X)≤z*(G*S) at lower
  change l*(z*G)≤(z-1)*b^k at lo
  change b^k≤u*G at hi
  constructor
  · apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos zp gp)
    calc
      (z*G)*(l*X) = (l*(z*G))*X := by grind
      _ ≤ ((z-1)*b^k)*X := Nat.mul_le_mul_right _ lo
      _ = (z-1)*(b^k*X) := Nat.mul_assoc _ _ _
      _ ≤ z*(G*S) := lower
      _ = _ := by grind
  · apply Nat.le_of_mul_le_mul_left _ gp
    calc
      G*S ≤ b^k*X := upper
      _ ≤ (u*G)*X := Nat.mul_le_mul_right _ hi
      _ = _ := by grind

theorem oriented_lower (a b M z l₁ l₃ l₉ u₅ u₇ F : Nat) (ab : a<b)
    (zp : 0<z) (tail : z*a^(M+1)≤b^(M+1))
    (h₁ : low a b z 1 l₁) (h₃ : low a b z 3 l₃) (h₉ : low a b z 9 l₉)
    (h₅ : high a b 5 u₅) (h₇ : high a b 7 u₇)
    (slope : F+8+2*u₅+12*u₇≤16*l₁+8*l₃+6*l₉) :
    F*(8*b^(9*M))≤8*oriented (weight a b M) (M+1) := by
  let X := b^(9*M)
  let S := fun k => total (atom a b M k) (M+1)
  let W := weight a b M
  have wide (k : Nat) (kp : 0<k) : high a b k (b^k) := by
    have aa := Nat.pow_lt_pow_left ab (Nat.ne_of_gt kp)
    have gp : 1≤b^k-a^k := by omega
    simpa only [high,Nat.mul_one] using Nat.mul_le_mul_left (b^k) gp
  have lo₁ : l₁*X≤S 1 := (sandwich a b M 1 z l₁ _ ab (by decide) (by decide) zp tail h₁ (wide 1 (by decide))).1
  have lo₃ : l₃*X≤S 3 := (sandwich a b M 3 z l₃ _ ab (by decide) (by decide) zp tail h₃ (wide 3 (by decide))).1
  have lo₉ : l₉*X≤S 9 := (sandwich a b M 9 z l₉ _ ab (by decide) (by decide) zp tail h₉ (wide 9 (by decide))).1
  have hi₅ : S 5≤u₅*X := (sandwich a b M 5 z 0 u₅ ab (by decide) (by decide) zp tail (by simp [low]) h₅).2
  have hi₇ : S 7≤u₇*X := (sandwich a b M 7 z 0 u₇ ab (by decide) (by decide) zp tail (by simp [low]) h₇).2
  have cells := sumCells a b M (M+1) (Nat.le_of_lt ab) (Nat.le_refl _)
  change total W (M+1)+S 5+6*S 7=8*S 1+4*S 3+3*S 9 at cells
  have zero : W 0=8*X := zeroCharge a b M
  have orient := shape W M
  rw [zero] at orient
  have scaled := Nat.mul_le_mul_right X slope
  simp only [Nat.add_mul,Nat.mul_assoc] at scaled
  have target : F*X≤oriented W (M+1) := by omega
  calc
    F*(8*X)=8*(F*X) := by grind
    _ ≤ 8*oriented W (M+1) := Nat.mul_le_mul_left _ target

end Erdos41.SecondAngularEndpoints
#print axioms Erdos41.SecondAngularEndpoints.sandwich
#print axioms Erdos41.SecondAngularEndpoints.oriented_lower
