import Init

namespace MathFleet.W406.UniqueSupport

/-- The dyadic numerator over twice the old recurrence product lies in this window. -/
def Window (n t : Nat) : Prop := 15*t ≤ 16*n ∧ 32*n ≤ 33*t

theorem original43 : Window (2^24) (6*3^2*(13*19*31*43)) := by
  unfold Window
  decide +kernel

/-- In the registered successor, the common factor is the three-power times the
product of the removed primes. The two exact identities preserve the ratio. -/
theorem edge {n t p newN newT factor : Nat} (w : Window n t) (openNode : n<t)
    (large : 47≤p) (pos : 0<factor) (num : newN*factor=n*(p+1))
    (den : newT*factor=t*p) : Window newN newT := by
  constructor
  · apply Nat.le_of_mul_le_mul_right (c:=factor)
    · calc
        (15*newT)*factor = 15*(t*p) := by rw [Nat.mul_assoc, den]
        _ ≤ (16*n)*p := by simpa only [Nat.mul_assoc] using Nat.mul_le_mul_right p w.1
        _ ≤ (16*n)*(p+1) := Nat.mul_le_mul_left _ (Nat.le_succ _)
        _ = (16*newN)*factor := by simp only [Nat.mul_assoc, num]
    · exact pos
  · apply Nat.le_of_mul_le_mul_right (c:=factor)
    · calc
        (32*newN)*factor = (32*n)*(p+1) := by simp only [Nat.mul_assoc, num]
        _ ≤ (32*t)*(p+1) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.le_of_lt openNode))
        _ = t*(32*(p+1)) := by simp only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]
        _ ≤ t*(33*p) := Nat.mul_le_mul_left _ (by omega)
        _ = 33*(t*p) := by simp only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]
        _ = (33*newT)*factor := by simp only [Nat.mul_assoc,den]
    · exact pos

private theorem ordered {a b c d s : Nat} (order : a≤b) (hc : c≤2) (hd : d≤2)
    (left : Window (2^a) (6*3^c*s)) (right : Window (2^b) (6*3^d*s)) :
    a=b ∧ c=d := by
  have pos : 0<2^a := Nat.pow_pos (by decide)
  have casesC : c=0 ∨ c=1 ∨ c=2 := by omega
  have casesD : d=0 ∨ d=1 ∨ d=2 := by omega
  have near : b<a+4 := by
    apply Nat.lt_of_not_ge
    intro far
    have raised : 2^(a+4) ≤ 2^b := Nat.pow_le_pow_right (by decide) far
    rcases casesC with rfl | rfl | rfl <;> rcases casesD with rfl | rfl | rfl <;>
      simp [Window, Nat.pow_add] at left right raised <;> omega
  have casesB : b=a ∨ b=a+1 ∨ b=a+2 ∨ b=a+3 := by omega
  rcases casesC with rfl | rfl | rfl <;> rcases casesD with rfl | rfl | rfl <;>
    rcases casesB with hb | hb | hb | hb <;> subst b <;>
    simp [Window, Nat.pow_add] at left right ⊢ <;> omega

/-- Throughout the finite-43 tree the product of the prime support by itself
determines both the dyadic exponent and the number of remaining threes. -/
theorem support_determines_parameters {a b c d s : Nat} (hc : c≤2) (hd : d≤2)
    (left : Window (2^a) (6*3^c*s)) (right : Window (2^b) (6*3^d*s)) :
    a=b ∧ c=d := by
  by_cases h : a≤b
  · exact ordered h hc hd left right
  · obtain ⟨power,threes⟩ := ordered (by omega : b≤a) hd hc right left
    exact ⟨power.symm,threes.symm⟩

#print axioms original43
#print axioms edge
#print axioms support_determines_parameters
end MathFleet.W406.UniqueSupport
