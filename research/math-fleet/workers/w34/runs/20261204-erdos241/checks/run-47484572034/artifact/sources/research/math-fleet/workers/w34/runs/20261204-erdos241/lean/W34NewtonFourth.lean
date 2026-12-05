import W34TwoLabelMoments

/-! Power sums 1, 2 and 4 separate an unordered triple when its sum is nonzero. -/

namespace W34NewtonFourth

variable {K : Type*} [Field K]

def second (a b c : K) : K := a*b + b*c + c*a

def third (a b c : K) : K := a*b*c

def rootsTriple (a b c : K) : Multiset K := {a} + {b} + {c}

theorem fourth_power_identity (a b c : K) :
    a^4 + b^4 + c^4 =
    (a+b+c)^4 - 4*(a+b+c)^2*second a b c + 2*(second a b c)^2 +
      4*(a+b+c)*third a b c := by
  unfold second third
  ring

theorem elementary_of_power_sums
    (a b c x y z : K) (hchar : (2 : K) ≠ 0) (hnonzero : a+b+c ≠ 0)
    (h₁ : a+b+c=x+y+z) (h₂ : a^2+b^2+c^2=x^2+y^2+z^2)
    (h₄ : a^4+b^4+c^4=x^4+y^4+z^4) :
    second a b c = second x y z ∧ third a b c = third x y z := by
  have hsecond' : (2 : K)*(second a b c-second x y z)=0 := by
    unfold second
    linear_combination (a+b+c+(x+y+z))*h₁ - h₂
  have hs : second a b c = second x y z :=
    sub_eq_zero.mp ((mul_eq_zero.mp hsecond').resolve_left hchar)
  rw [fourth_power_identity a b c, fourth_power_identity x y z, ← h₁, ← hs] at h₄
  have hthird' : ((2 : K)*2*(a+b+c))*(third a b c-third x y z)=0 := by
    linear_combination h₄
  exact ⟨hs, sub_eq_zero.mp ((mul_eq_zero.mp hthird').resolve_left
    (mul_ne_zero (mul_ne_zero hchar hchar) hnonzero))⟩

theorem rootsTriple_eq_of_power_sums
    (a b c x y z : K) (hchar : (2 : K) ≠ 0) (hnonzero : a+b+c ≠ 0)
    (h₁ : a+b+c=x+y+z) (h₂ : a^2+b^2+c^2=x^2+y^2+z^2)
    (h₄ : a^4+b^4+c^4=x^4+y^4+z^4) :
    rootsTriple a b c = rootsTriple x y z := by
  obtain ⟨hs, ht⟩ :=
    elementary_of_power_sums a b c x y z hchar hnonzero h₁ h₂ h₄
  have hp : (a-x)*(a-y)*(a-z)=0 := by
    unfold second at hs
    unfold third at ht
    linear_combination a^2*h₁ - a*hs + ht
  have hroot : a=x ∨ a=y ∨ a=z := by
    simpa only [mul_eq_zero, sub_eq_zero, or_assoc] using hp
  rcases hroot with hx | hy | hz
  · subst x
    have hl : b+c=y+z := by linear_combination h₁
    have hq : b^2+c^2=y^2+z^2 := by linear_combination h₂
    rcases W34TwoLabelMoments.pair_eq_or_swap b c y z hchar hl hq with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> unfold rootsTriple <;> ac_rfl
  · subst y
    have hl : b+c=x+z := by linear_combination h₁
    have hq : b^2+c^2=x^2+z^2 := by linear_combination h₂
    rcases W34TwoLabelMoments.pair_eq_or_swap b c x z hchar hl hq with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> unfold rootsTriple <;> ac_rfl
  · subst z
    have hl : b+c=x+y := by linear_combination h₁
    have hq : b^2+c^2=x^2+y^2 := by linear_combination h₂
    rcases W34TwoLabelMoments.pair_eq_or_swap b c x y hchar hl hq with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> unfold rootsTriple <;> ac_rfl

end W34NewtonFourth
