import Init

/-!
# A cyclic translate with every prefix at least its mean

If a cumulative count gains K after each period P, the discrepancy
P * count(n) - K * n is periodic. Starting it at a minimum gives the
lower bound at every prefix of the rotated period.
-/

namespace SidonRotation

private theorem minimum_prefix (f : Nat → Int) (n : Nat) :
    ∃ t ≤ n, ∀ k ≤ n, f t ≤ f k := by
  induction n with
  | zero =>
    refine ⟨0, Nat.le_refl _, fun k hk => ?_⟩
    have heq : k = 0 := by omega
    subst k
    exact Int.le_refl _
  | succ n ih =>
    obtain ⟨t, ht, hmin⟩ := ih
    by_cases h : f t ≤ f (n + 1)
    · refine ⟨t, by omega, fun k hk => ?_⟩
      by_cases hk' : k ≤ n
      · exact hmin k hk'
      · have : k = n + 1 := by omega
        simpa only [this] using h
    · refine ⟨n + 1, Nat.le_refl _, fun k hk => ?_⟩
      by_cases hk' : k ≤ n
      · have := hmin k hk'
        omega
      · have : k = n + 1 := by omega
        simp [this]

theorem exists_rotation (f : Nat → Int) {p : Nat} (hp : 0 < p)
    (periodic : ∀ n, f (n + p) = f n) :
    ∃ t < p, ∀ k ≤ p, f t ≤ f (t + k) := by
  obtain ⟨t, ht, hmin⟩ := minimum_prefix f (p - 1)
  refine ⟨t, by omega, fun k hk => ?_⟩
  by_cases h : t + k < p
  · exact hmin _ (by omega)
  · have hmod : t + k - p ≤ p - 1 := by omega
    have heq : t + k - p + p = t + k := by omega
    have hper := periodic (t + k - p)
    rw [heq] at hper
    rw [hper]
    exact hmin _ hmod

theorem prefix_at_least_mean (count : Nat → Int) {p : Nat} (hp : 0 < p)
    (mass : Int) (gain : ∀ n, count (n + p) = count n + mass) :
    ∃ t < p, ∀ k ≤ p, mass * (k : Int) ≤ (p : Int) * (count (t + k) - count t) := by
  let f (n : Nat) := (p : Int) * count n - mass * (n : Int)
  have periodic (n : Nat) : f (n + p) = f n := by
    simp only [f, gain, Int.natCast_add, Int.mul_add]
    rw [Int.mul_comm (p : Int) mass]
    omega
  obtain ⟨t, ht, h⟩ := exists_rotation f hp periodic
  refine ⟨t, ht, fun k hk => ?_⟩
  have h' := h k hk
  simp only [f, Int.natCast_add, Int.mul_add] at h'
  rw [Int.mul_sub]
  omega

end SidonRotation
