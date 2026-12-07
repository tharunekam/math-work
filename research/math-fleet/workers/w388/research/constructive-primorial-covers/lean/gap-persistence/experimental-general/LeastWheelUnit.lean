prelude
import Init.Classical
import Init.Data.Nat.Coprime
import Init.Omega

namespace W388GapPersistence

/-- A finite initial segment contains a least witness as soon as it contains any witness. -/
private theorem least_witness {P : Nat → Prop} (n : Nat) (hn : P n) :
    ∃ s, s ≤ n ∧ P s ∧ ∀ i, i < s → ¬P i := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases Classical.em (∃ j, j < n ∧ P j) with
    | inl h =>
      obtain ⟨j, jn, hj⟩ := h
      obtain ⟨s, sj, hs, hlow⟩ := ih j jn hj
      exact ⟨s, Nat.le_trans sj (Nat.le_of_lt jn), hs, hlow⟩
    | inr h => exact ⟨n, Nat.le_refl _, hn, fun i hi hp => h ⟨i, hi, hp⟩⟩

/-- An ordinary wheel of size at least three has a least nontrivial unit strictly inside
    its first period. It is at most every fresh modulus and is indecomposable into two
    nontrivial natural factors. -/
theorem least_wheel_unit {m : Nat} (hm : 3 ≤ m) :
    ∃ s, 2 ≤ s ∧ s < m ∧ m.Coprime s ∧
      (∀ j, 2 ≤ j → j < s → ¬m.Coprime j) ∧
      (∀ q, 2 ≤ q → m.Coprime q → s ≤ q) ∧
      (∀ a b, a*b = s → a = 1 ∨ b = 1) := by
  have last : m.Coprime (m-1) := by
    simp only [Nat.Coprime, Nat.gcd_self_sub_right (by omega : 1 ≤ m), Nat.gcd_one_right]
  obtain ⟨s, bound, ⟨two, cop⟩, small⟩ :=
    least_witness (P := fun i => 2 ≤ i ∧ m.Coprime i) (m-1) ⟨by omega, last⟩
  refine ⟨s, two, by omega, cop, fun j lo hi hj => small j hi ⟨lo,hj⟩, ?_, ?_⟩
  · intro q lo hq
    cases Nat.le_total s q with
    | inl h => exact h
    | inr h =>
      cases Nat.eq_or_lt_of_le h with
      | inl e => omega
      | inr h' => exact False.elim (small q h' ⟨lo,hq⟩)
  · intro a b hab
    cases Classical.em (a=1) with
    | inl h => exact Or.inl h
    | inr a1 =>
      apply Or.inr
      apply Classical.byContradiction
      intro b1
      have apos : 0 < a := by
        cases a with
        | zero => simp at hab; omega
        | succ a => omega
      have bpos : 0 < b := by
        cases b with
        | zero => simp at hab; omega
        | succ b => omega
      have alt : a < s := by
        have h := Nat.mul_lt_mul_of_pos_left (show 1 < b by omega) apos
        simpa only [Nat.mul_one, hab] using h
      have c : m.Coprime (a*b) := hab.symm ▸ cop
      exact small a alt ⟨by omega, (Nat.coprime_mul_iff_right.mp c).1⟩

#print axioms least_wheel_unit

end W388GapPersistence
