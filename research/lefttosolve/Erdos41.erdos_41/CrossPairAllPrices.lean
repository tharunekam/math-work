module
prelude
public import CrossPairWindowPrice

@[expose] public section
namespace Erdos41.CrossPairAllPrices
open ListTripleBridge CrossPairProgressions

/-- The rank loss from superquadratic progressions escapes every fixed
cubic coefficient on arbitrarily late ranks, without a liminf theorem. -/
theorem cofinal {P : Nat → Prop} (B : Unique P) (f : Nat → Nat)
    (sites : ∀i,P (f i)) (inc : ∀i j,i<j → f i<f j)
    (wide : ∀C : Nat,∃s w x : Nat,0<s ∧ C*(s+1)^2<w ∧
      ∀i,i<w+2 → InTwo P (x+i*s)) (p n : Nat) :
    ∃j,n<j ∧ p*(j+1)^3<f j := by
  let C := 2*p+f n+1
  obtain ⟨s,w,x,pos,tall,full⟩ := wide C
  have rank := CrossPairWindowPrice.rank_price B f sites inc pos full
  have sq : 1≤(s+1)^2 := Nat.succ_le_of_lt (Nat.pow_pos (Nat.zero_lt_succ s))
  have big : C<w := Nat.lt_of_le_of_lt
    (by simpa only [Nat.mul_one] using Nat.mul_le_mul_left C sq) tall
  have ws : w≤w*s := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left w (Nat.succ_le_of_lt pos)
  have late : n<s := by
    rcases Nat.lt_or_ge n s with done|back
    · exact done
    · have weak : f s≤f n := by
        rcases Nat.lt_or_ge s n with strict|same
        · exact Nat.le_of_lt (inc _ _ strict)
        · have eq : s=n := by omega
          rw [eq]
          exact Nat.le_refl _
      unfold C at big
      omega
  have large : 2*p*(s+1)^2<w := Nat.lt_of_le_of_lt
    (Nat.mul_le_mul_right _ (by unfold C; omega : 2*p≤C)) tall
  have gain : p*(s+1)^3<w*s := calc
    p*(s+1)^3 = (p*(s+1)^2)*(s+1) := by
      simp only [Nat.pow_succ,Nat.pow_zero,Nat.one_mul]
      simp only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]
    _ ≤ (p*(s+1)^2)*(2*s) := Nat.mul_le_mul_left _ (by omega)
    _ = (2*p*(s+1)^2)*s := by simp only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]
    _ < w*s := Nat.mul_lt_mul_of_pos_right large pos
  exact ⟨s,late,by omega⟩

end Erdos41.CrossPairAllPrices
#print axioms Erdos41.CrossPairAllPrices.cofinal
