import PrimeIndex

namespace A257926Finite

open OMA.S_oeis_a257926

/-- The unbounded per-index assertion shared by both halves of the canonical reduction. -/
def ProductWitness (n : ℕ) : Prop :=
  ∃ k i j : ℕ, 1 ≤ k ∧ 0 < i ∧ i < j ∧
    prime (k*n) + 2 = prime (i*n) * prime (j*n)

theorem ProductWitness.of_dvd {n m : ℕ} (hm : 0 < m) (hd : n ∣ m)
    (w : ProductWitness m) : ProductWitness n := by
  obtain ⟨c,rfl⟩ := hd
  have hc : 0 < c := by
    by_contra! h
    have hz : c = 0 := by omega
    simp [hz] at hm
  obtain ⟨k,i,j,hk,hi,hij,he⟩ := w
  have hr (z : ℕ) : z*c*n = z*(n*c) := by ac_rfl
  refine ⟨k*c, i*c, j*c, Nat.mul_pos (by omega) hc, Nat.mul_pos hi hc,
    Nat.mul_lt_mul_of_pos_right hij hc, ?_⟩
  simpa only [hr] using he

end A257926Finite
