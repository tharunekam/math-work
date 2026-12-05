namespace Nagell164

private theorem no_quadratic_square {x z : ℕ} (hx : 0 < x) :
    x ^ 2 + x + 1 ≠ z ^ 2 := by
  intro h
  by_cases hz : z ≤ x
  · have := Nat.pow_le_pow_left hz 2
    omega
  · have := Nat.pow_le_pow_left (show x + 1 ≤ z by omega) 2
    nlinarith

private theorem scaled_form {x z : ℕ} (h : x ^ 2 + x + 1 = 3 * z) :
    ∃ s : ℕ, x = 3 * s + 1 ∧ 3*s^2 + 3*s + 1 = z := by
  let s := x / 3
  have hx : x = 3*s ∨ x = 3*s+1 ∨ x = 3*s+2 := by dsimp [s]; omega
  rcases hx with h0 | h1 | h2
  · rw [h0] at h
    ring_nf at h
    omega
  · refine ⟨s, h1, ?_⟩
    rw [h1] at h
    nlinarith
  · rw [h2] at h
    ring_nf at h
    omega

theorem classify_all
    (quartic : ∀ {s y : ℕ}, 3*s^2 + 3*s + 1 = y^4 → s=0)
    (x y m : ℕ) (hm : 3 ≤ m) :
    (x ^ 2 + x + 1 = y ^ m → x = 0 ∨ x = 18) ∧
    (x ^ 2 + x + 1 = 3 * y ^ m → x = 1) := by
  rcases four_or_odd_prime m hm with h4 | ⟨p,hp,ho,hd⟩
  · obtain ⟨k,rfl⟩ := h4
    let u := y ^ k
    have hy : y ^ (4 * k) = u ^ 4 := by simp only [u, ← pow_mul, Nat.mul_comm k 4]
    rw [hy]
    constructor
    · intro h
      by_cases hx : x = 0
      · exact Or.inl hx
      · exact (no_quadratic_square (z := u^2) (by omega : 0<x)
          (by simpa only [← pow_mul] using h)).elim
    · intro h
      obtain ⟨s,hs,he⟩ := scaled_form h
      have := quartic he
      omega
  · obtain ⟨k,rfl⟩ := hd
    let u := y ^ k
    have hy : y ^ (p * k) = u ^ p := by simp only [u, ← pow_mul, Nat.mul_comm k p]
    rw [hy]
    by_cases hp3 : p=3
    · subst p
      constructor
      · intro h
        rcases A227864.CubicField.cube_classification h with h0|h18
        · exact Or.inl h0.1
        · exact Or.inr h18.1
      · intro h
        obtain ⟨s,hs,he⟩ := scaled_form h
        by_contra hn
        exact A208242.ConsecutiveCubes.no_cube (by omega : 0<s) he
    · have hpgt : 3<p := by
        have := hp.two_le
        obtain ⟨t,ht⟩ := ho
        omega
      constructor
      · intro h
        by_cases hx : x=0
        · exact Or.inl hx
        · exact (A208242.NagellQuadratic.no_large_prime (by omega : 0<x) hp hpgt h).elim
      · intro h
        obtain ⟨s,hs,he⟩ := scaled_form h
        by_contra hn
        exact A208242.ConsecutiveCubes.no_large_prime (by omega : 0<s) hp hpgt he

end Nagell164
