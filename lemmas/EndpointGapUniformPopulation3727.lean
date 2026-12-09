module

public import EndpointGapDenseBand3727

/-! Linear density of nonfixed endpoint exchanges at every sufficiently large horizon. -/

@[expose] public section

namespace EndpointGapDenseBand

open Finset EndpointGapInvolution EndpointGapPopulation



/-- Every sufficiently large horizon lies within a factor of sixteen of a
fourth power whose base already reaches the prescribed threshold. -/
theorem quartic_cover {H N : Nat} (hH : max 1 (N ^ 4) ≤ H) :
    ∃ n ≥ N, n ^ 4 ≤ H ∧ H < 16 * n ^ 4 := by
  let s := Nat.sqrt H
  let n := Nat.sqrt s
  have fourth (k : Nat) : k ^ 4 = (k * k) * (k * k) := by
    calc
      k ^ 4 = k ^ 2 * k ^ 2 := Nat.pow_add k 2 2
      _ = _ := by rw [Nat.pow_two]
  have lower : n ^ 4 ≤ H := by
    rw [fourth]
    exact Nat.le_trans (Nat.mul_self_le_mul_self (Nat.sqrt_le s)) (Nat.sqrt_le H)
  have upper : H < (n + 1) ^ 4 := by
    rw [fourth]
    exact Nat.lt_of_lt_of_le (Nat.lt_succ_sqrt H)
      (Nat.mul_self_le_mul_self (Nat.lt_succ_sqrt s))
  have cutoff : N ^ 4 ≤ H := Nat.le_trans (Nat.le_max_right _ _) hH
  have large : N ≤ n := by
    apply Nat.le_of_not_gt
    intro small
    exact (Nat.not_lt_of_ge cutoff) (Nat.lt_of_lt_of_le upper (Nat.pow_le_pow_left small 4))
  have positive : 0 < n := by
    have hOne : 1 ≤ H := Nat.le_trans (Nat.le_max_left _ _) hH
    by_cases hz : n = 0
    · have bad : H < 1 := by simpa only [hz, Nat.zero_add, Nat.one_pow] using upper
      omega
    · omega
  refine ⟨n, large, lower, ?_⟩
  calc
    H < (n + 1) ^ 4 := upper
    _ ≤ (2 * n) ^ 4 := Nat.pow_le_pow_left (by omega) 4
    _ = 16 * n ^ 4 := Nat.mul_pow 2 n 4


/-- Enlarging the observation horizon preserves every previously counted exchange. -/
theorem exchangedPairs_mono (b : Nat → Nat) (K : Nat) {H H' : Nat} (le : H ≤ H') :
    exchangedPairs b H K ⊆ exchangedPairs b H' K := by
  intro p hp
  have included : remoteBand b H K ⊆ remoteBand b H' K := by
    intro d hd
    obtain ⟨band,far⟩ := mem_filter.mp hd
    obtain ⟨range,exponents⟩ := mem_filter.mp band
    have bounds := mem_Icc.mp range
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨bounds.1,bounds.2.trans le⟩,exponents⟩,far⟩
  obtain ⟨near,moved⟩ := mem_filter.mp hp
  obtain ⟨pair,offset⟩ := mem_filter.mp near
  obtain ⟨first,second⟩ := mem_product.mp pair
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨included first,included second⟩,offset⟩,moved⟩

/-- At every sufficiently large horizon, positively many pairs inside the
(1,3/2) band have a nonfixed exchange at an offset at most 4c. -/
theorem uniform_population {b : Nat → Nat} (code : Consistent b) {c L : Nat}
    (density : ∀ H ≥ L, H ≤ c * (bandLabels b H).card) :
    ∃ H₀, ∀ H ≥ H₀, H < 16 * ((exchangedPairs b H (4*c)).card * (4*c+1)) := by
  obtain ⟨N,pop⟩ := linear_population code density
  refine ⟨max 1 (N^4),?_⟩
  intro H late
  obtain ⟨n,nlarge,nH,Hn⟩ := quartic_cover (N := N) (H := H) late
  have lower := (Nat.div_lt_iff_lt_mul (Nat.zero_lt_succ _)).mp (pop n nlarge)
  have inclusion := card_le_card (exchangedPairs_mono b (4*c) nH)
  exact Hn.trans_le (Nat.mul_le_mul_left 16 (lower.le.trans (Nat.mul_le_mul_right _ inclusion)))

/-- The registered density hypothesis forces exchanges at all large horizons. -/
theorem uniform_population_of_registered_densities {b : Nat → Nat} (code : Consistent b)
    (density : ∀ p q t : Nat, q ≤ p → p < t → t ≤ 2*q →
      ∃ c L : Nat, 0 < c ∧ ∀ H ≥ L, H ≤ c * ((Icc 1 H).filter
        (fun d => d^p < (b d)^q ∧ (b d)^q < d^t)).card) :
    ∃ c > 0, ∃ H₀, ∀ H ≥ H₀, H < 16 * ((exchangedPairs b H (4*c)).card * (4*c+1)) := by
  obtain ⟨c,L,pos,band⟩ := density 2 2 3 (by decide) (by decide) (by decide)
  exact ⟨c,pos,uniform_population code (L := L) band⟩

end EndpointGapDenseBand
