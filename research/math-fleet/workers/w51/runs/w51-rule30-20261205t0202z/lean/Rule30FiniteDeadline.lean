import Rule30WestInverse
import Rule30StripBranch

/-! Effective arbitrary-depth branch deadlines under a repeating singleton
center. At later age U the left edge furnishes a distinguishing cell of
depth U. The trajectory comparison uses U+1 center samples and U eastern
samples. This reuses the finite left inversion in Rule30WestInverse. -/

namespace W51.Rule30Strip

theorem left_exterior (t : ℕ) (i : ℤ) (outside : i < -(t : ℤ)) :
    Rule30.state t i = false := by
  induction t generalizing i with
  | zero =>
    have hne : i ≠ 0 := by omega
    simp [hne]
  | succ t ih =>
    change xor (Rule30.state t (i - 1)) (Rule30.state t i || Rule30.state t (i + 1)) = false
    simp [ih (i - 1) (by omega), ih i (by omega), ih (i + 1) (by omega)]

theorem left_edge (t : ℕ) : Rule30.state t (-(t : ℤ)) = true := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Rule30.state_succ, Rule30.step]
    have eqr : -((t + 1 : ℕ) : ℤ) + 1 = -(t : ℤ) := by omega
    calc
      _ = xor false (false || true) := by
        rw [left_exterior t (-((t + 1 : ℕ) : ℤ) - 1) (by omega),
          left_exterior t (-((t + 1 : ℕ) : ℤ)) (by omega), eqr, ih]
      _ = true := rfl

/-- For two actual ages T<U, identical center samples through tick U force a
site-1 discrepancy strictly before tick U. -/
theorem finite_distinguishes (T U : ℕ) (ages : T < U)
    (clock : ∀ h ≤ U, Rule30.centerColumn (T + h) = Rule30.centerColumn (U + h)) :
    ∃ h < U, cell (T + h) 1 ≠ cell (U + h) 1 := by
  classical
  by_contra absent
  have east (h : ℕ) (hh : h < U) : Rule30.state (T + h) 1 = Rule30.state (U + h) 1 :=
    Classical.byContradiction fun hne => absent ⟨h, hh, hne⟩
  let c : ℕ → Bool := fun h => Rule30.centerColumn (T + h)
  let e : ℕ → Bool := fun h => Rule30.state (T + h) 1
  have earlier := W51.WestInverse.window_test T U c e (fun _ _ => rfl)
    (fun _ _ => rfl) U (Nat.le_refl _)
  have later := W51.WestInverse.window_test U U c e clock east U (Nat.le_refl _)
  have edge_eq := earlier.symm.trans later
  rw [left_exterior T (-(U : ℤ)) (by omega), left_edge U] at edge_eq
  cases edge_eq

/-- No auxiliary window-complexity assumption is required. For every block
of 2^d+1 epoch starts under a hypothetical period, two strips branch at
their eastern boundary before the explicit deadline given by the later age. -/
theorem finite_deadline (N p s d : ℕ) (hp : 0 < p) (hd : 0 < d)
    (period : ∀ t : ℕ, N ≤ t → Rule30.centerColumn (t + p) = Rule30.centerColumn t) :
    ∃ i j r : ℕ, s ≤ i ∧ i < j ∧ j ≤ s + 2 ^ d ∧ r + 1 < N + p * j ∧
      Agree (N + p * i + r) (N + p * j + r) d ∧
      cell (N + p * i + r) d = false ∧
      cell (N + p * i + r) (d + 1) ≠ cell (N + p * j + r) (d + 1) := by
  classical
  have aligned (i r : ℕ) : Rule30.centerColumn (N + p * i + r) = Rule30.centerColumn (N + r) := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [Nat.mul_succ, show N + (p * i + p) + r = (N + p * i + r) + p by omega]
      exact (period (N + p * i + r) (by omega)).trans ih
  let f : Fin (2 ^ d + 1) → Fin d → Bool :=
    fun i k => cell (N + p * (s + i.val)) (k.val + 1)
  obtain ⟨a, b, hne, hsame⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp)
  have both : ∃ i j : Fin (2 ^ d + 1), i < j ∧ f i = f j := by
    rcases lt_or_gt_of_ne hne with h | h
    · exact ⟨a, b, h, hsame⟩
    · exact ⟨b, a, h, hsame.symm⟩
  obtain ⟨i, j, hij, heq⟩ := both
  have hval : i.val < j.val := hij
  have hi' : s + i.val < s + j.val := by omega
  have hj' : s + j.val ≤ s + 2 ^ d := by have := j.isLt; omega
  let T := N + p * (s + i.val)
  let U := N + p * (s + j.val)
  have age_lt : T < U := Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left hi' hp) N
  have walls (r : ℕ) : Rule30.centerColumn (T + r) = Rule30.centerColumn (U + r) :=
    (aligned (s + i.val) r).trans (aligned (s + j.val) r).symm
  have initial : Agree T U d := by
    intro k hk
    cases k with
    | zero => simpa [cell, Rule30.centerColumn] using walls 0
    | succ k => exact congrFun heq (⟨k, by omega⟩ : Fin d)
  obtain ⟨h, hh, mismatch⟩ := finite_distinguishes T U age_lt (fun r _ => walls r)
  obtain ⟨r, hr, common, white, exterior⟩ :=
    cut_of_discrepancy T U d h hd initial (fun r _ => walls r) mismatch
  have expiry : r + 1 < U := by omega
  exact ⟨s + i.val, s + j.val, r, by omega, hi', hj', expiry, common, white, exterior⟩

#print axioms finite_deadline

end W51.Rule30Strip
