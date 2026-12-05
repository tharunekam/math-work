prelude
import Init.Data.Nat.Lcm
import Init.Data.List.Lemmas
import Init.Omega
import Init.RCases

namespace A401119.SupportGluing

def commonModulus : List Nat → Nat
  | [] => 1
  | t :: ts => Nat.lcm (2*t) (commonModulus ts)

private theorem common_dvd {z : Nat} (steps : List Nat)
    (h : ∀ t ∈ steps, 2*t ∣ z) : commonModulus steps ∣ z := by
  induction steps with
  | nil => exact Nat.one_dvd _
  | cons t ts ih =>
    apply Nat.lcm_dvd (h t (by simp))
    exact ih (fun u hu => h u (by simp [hu]))

/-- Rotate one endpoint of a three-bit support to zero. The local
endpoint and midpoint congruences identify the other two positions. -/
theorem glued_support {s x y : Nat} (hs : 0 < s) (hx : 0 < x)
    (hxb : x < 4*s) (hyb : y < 4*s) (steps : List Nat)
    (cover : commonModulus steps = 2*s)
    (local_support : ∀ t ∈ steps, 2*t ∣ x ∧ 2*t ∣ y+s) :
    x = 2*s ∧ (y = s ∨ y = 3*s) := by
  have xd := common_dvd steps (fun t ht => (local_support t ht).1)
  have yd := common_dvd steps (fun t ht => (local_support t ht).2)
  rw [cover] at xd yd
  obtain ⟨i, hi⟩ := xd
  obtain ⟨j, hj⟩ := yd
  have ix : i < 2 := by
    apply Nat.lt_of_not_ge
    intro bad
    have bound := Nat.mul_le_mul_left (2*s) bad
    omega
  have jx : j < 3 := by
    apply Nat.lt_of_not_ge
    intro bad
    have bound := Nat.mul_le_mul_left (2*s) bad
    omega
  have i1 : i = 1 := by
    rcases Nat.eq_zero_or_pos i with h | h
    · simp [h] at hi
      omega
    · omega
  constructor
  · simpa [i1] using hi
  · have jo : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    rcases jo with h | h | h
    · simp [h] at hj
      omega
    · left
      simp [h] at hj
      omega
    · right
      simp [h] at hj
      omega

theorem cover_1260 : commonModulus [1,3,5,7,9] = 630 := by decide

end A401119.SupportGluing

#print axioms A401119.SupportGluing.glued_support
#print axioms A401119.SupportGluing.cover_1260
