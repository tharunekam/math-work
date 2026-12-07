prelude
import Init.Omega
import Init.Classical
import Init.Data.Nat.Coprime
import GapAdjacency

namespace W388GapPersistence

/-- An ordinary gap between consecutive reduced residues below the modulus. -/
def IsGap (modulus a b : Nat) : Prop :=
  a < b ∧ b < modulus ∧ modulus.Coprime a ∧ modulus.Coprime b ∧
    ∀ c, a < c → c < b → ¬ modulus.Coprime c

private theorem three_choices {A B : Nat → Prop}
    (ha : A 0 → ¬ A 1 ∧ ¬ A 2) (ha12 : A 1 → ¬ A 2)
    (hb : B 0 → ¬ B 1 ∧ ¬ B 2) (hb12 : B 1 → ¬ B 2) :
    ∃ i, i ≤ 2 ∧ ¬ A i ∧ ¬ B i := by
  cases Classical.em (A 0) with
  | inl a =>
    cases Classical.em (B 1) with
    | inl b => exact ⟨2, by decide, (ha a).2, hb12 b⟩
    | inr b => exact ⟨1, by decide, (ha a).1, b⟩
  | inr a =>
    cases Classical.em (B 0) with
    | inr b => exact ⟨0, by decide, a, b⟩
    | inl b =>
      cases Classical.em (A 1) with
      | inl a1 => exact ⟨2, by decide, ha12 a1, (hb b).2⟩
      | inr a1 => exact ⟨1, by decide, a1, (hb b).1⟩

private theorem first_two {q m x : Nat} (hm : ¬ q ∣ m) (hm2 : ¬ q ∣ 2*m) :
    q ∣ x + 0*m → (¬ q ∣ x + 1*m) ∧ (¬ q ∣ x + 2*m) := by
  simp only [Nat.zero_mul, Nat.add_zero, Nat.one_mul]
  intro hx
  exact ⟨fun h => hm ((Nat.dvd_add_iff_right hx).2 h),
    fun h => hm2 ((Nat.dvd_add_iff_right hx).2 h)⟩

private theorem last_two {q m x : Nat} (hm : ¬ q ∣ m) :
    q ∣ x + 1*m → ¬ q ∣ x + 2*m := by
  intro h1 h2
  apply hm
  apply (Nat.dvd_add_iff_right h1).2
  rw [show x+1*m+m=x+2*m by omega]
  exact h2

/-- Among the first three copies of an ordinary gap, one keeps both endpoints
    after multiplication by q whenever coprimality to q is equivalent to
    nondivisibility and q misses the two possible differences between copies. -/
theorem three_copy_lift {m q a b : Nat} (old : IsGap m a b)
    (size : 3 ≤ q) (one : ¬ q ∣ m) (two : ¬ q ∣ 2*m)
    (unit : ∀ x, (¬ q ∣ x) → q.Coprime x) :
    ∃ i, i ≤ 2 ∧ IsGap (m*q) (a+i*m) (b+i*m) := by
  obtain ⟨ab,bm,ma,mb,empty⟩ := old
  obtain ⟨i,hi,aq,bq⟩ := three_choices
    (A := fun j => q ∣ a+j*m) (B := fun j => q ∣ b+j*m)
    (first_two one two) (last_two one) (first_two one two) (last_two one)
  have bound1 : i*m ≤ 2*m := Nat.mul_le_mul_right m hi
  have bound2 : 3*m ≤ m*q := by
    rw [Nat.mul_comm m q]
    exact Nat.mul_le_mul_right m size
  have ma' : m.Coprime (a+i*m) := by
    simpa only [Nat.Coprime, Nat.gcd_add_mul_right_right] using ma
  have mb' : m.Coprime (b+i*m) := by
    simpa only [Nat.Coprime, Nat.gcd_add_mul_right_right] using mb
  refine ⟨i, hi, by omega, by omega, ma'.mul_left (unit _ aq), mb'.mul_left (unit _ bq), ?_⟩
  intro c ac cb cop
  have oldcop := (Nat.coprime_mul_iff_left.mp cop).1
  have h : c-i*m+i*m=c := by omega
  have back : m.Coprime (c-i*m) := by
    rw [← h] at oldcop
    exact (show m.Coprime (c-i*m) from
      by simpa only [Nat.Coprime, Nat.gcd_add_mul_right_right] using oldcop)
  exact empty (c-i*m) (by omega) (by omega) back

#print axioms three_copy_lift

end W388GapPersistence
