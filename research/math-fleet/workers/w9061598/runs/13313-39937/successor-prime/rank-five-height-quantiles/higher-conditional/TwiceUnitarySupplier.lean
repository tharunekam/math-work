import AffineChain

namespace E1052.AffineChain

/-- An odd divisor of twice a natural number already divides the number. -/
theorem odd_dvd_of_dvd_twice {m n : ℕ} (odd : m % 2 = 1)
    (divides : m ∣ 2 * n) : m ∣ n := by
  obtain ⟨k, hk⟩ := divides
  have parity : k % 2 = 0 := by
    calc
      k % 2 = ((m % 2) * (k % 2)) % 2 := by simp [odd]
      _ = (m * k) % 2 := (Nat.mul_mod m k 2).symm
      _ = (2 * n) % 2 := congrArg (fun t : ℕ => t % 2) hk.symm
      _ = 0 := by omega
  have doubled : k = 2 * (k / 2) := by omega
  refine ⟨k / 2, ?_⟩
  have eq : 2 * n = 2 * (m * (k / 2)) := by
    calc
      2 * n = m * k := hk
      _ = m * (2 * (k / 2)) := congrArg (fun t : ℕ => m * t) doubled
      _ = 2 * (m * (k / 2)) := Nat.mul_left_comm m 2 (k / 2)
  omega

/-- In the unitary divisor-sum product 2n, an odd simple prime of n can feed
only one member of any family whose two distinct factors divide the product. -/
theorem unique_supplier_of_odd_simple {ι : Type*} {p n : ℕ} (weight : ι → ℕ)
    (odd : p % 2 = 1) (simple : ¬ p * p ∣ n)
    (pair : ∀ i j, i ≠ j → weight i * weight j ∣ 2 * n)
    {i j : ι} (hi : p ∣ weight i) (hj : p ∣ weight j) : i = j := by
  refine unique_supplier weight ?_ pair hi hj
  intro bad
  apply simple
  refine odd_dvd_of_dvd_twice ?_ bad
  calc
    (p * p) % 2 = ((p % 2) * (p % 2)) % 2 := Nat.mul_mod p p 2
    _ = (1 * 1) % 2 := congrArg (fun k : ℕ => (k * k) % 2) odd
    _ = 1 := by decide

end E1052.AffineChain
