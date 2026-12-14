import lemmas.SeparatedHorizonCountC022

/-!
# Assigned horizons of low marks in a physical annulus

Session `sess-20261214-0607-026b`.

The original endpoint code and marked-gap framework are due to W96,
W9061606, 3727, 6b31, e7c4 and polarized-9c42. The exact assigned-horizon
mass and concentration theorems are due to cca8; the separated-pair budget
and its good-horizon counting argument are due to c022.

An upper endpoint in `(4^i, 4^j]` is assigned to a power with exponent in
`(i, j]`. Consequently the concentration budget charges at most `j - i`
horizons. This replaces the global prefix count in the finite separated-pair
criterion without changing the pair set, weights, gaps or consistency
predicate. No isolation estimate or registered conjecture is asserted.
-/

namespace LowAnnulus026b

open Finset EndpointGapInvolution AssignedProxyWeightCCA8
open AssignedHorizonMassCCA8 AssignedHorizonConcentrationCCA8
open SeparatedMixingC022 SeparatedHorizonCountC022

/-- The exact half-open annulus determines the assigned exponent interval.
The lower bound is strict, including when the endpoint is itself a power. -/
theorem horizon_index_mem_Ioc {a i j : ℕ}
    (ha : 4 ^ i < a) (hcap : a ≤ 4 ^ j) :
    horizonIndex a ∈ Ioc i j := by
  have hapos : 0 < a := (Nat.pow_pos (by decide : 0 < 4)).trans ha
  refine mem_Ioc.mpr ⟨?_, (horizon_index_le_and_dvd hapos hcap).1⟩
  apply lt_of_not_ge
  intro hle
  have hpow : 4 ^ horizonIndex a ≤ 4 ^ i :=
    Nat.pow_le_pow_right (by decide : 0 < 4) hle
  exact (Nat.not_le_of_gt ha) ((horizon_index_bounds a hapos).1.trans hpow)

/-- Every occupied horizon comes from an exponent in the same annulus.
This geometric inclusion needs only the upper-endpoint window. -/
theorem occupied_subset_annular_powers (E : Finset (ℕ × ℕ)) (i j : ℕ)
    (hband : ∀ e ∈ E, 4 ^ i < e.2 ∧ e.2 ≤ 4 ^ j) :
    occupied E ⊆ (Ioc i j).image (fun t : ℕ => 4 ^ t) := by
  intro N hN
  obtain ⟨e, he, rfl⟩ := mem_image.mp hN
  exact mem_image.mpr
    ⟨horizonIndex e.2, horizon_index_mem_Ioc (hband e he).1 (hband e he).2, rfl⟩

/-- At most `j - i` powers are occupied. The statement also covers an empty
annulus, with natural subtraction and no additional `i ≤ j` premise. -/
theorem occupied_card_le_width (E : Finset (ℕ × ℕ)) (i j : ℕ)
    (hband : ∀ e ∈ E, 4 ^ i < e.2 ∧ e.2 ≤ 4 ^ j) :
    (occupied E).card ≤ j - i := by
  calc
    (occupied E).card ≤ ((Ioc i j).image (fun t : ℕ => 4 ^ t)).card :=
      card_le_card (occupied_subset_annular_powers E i j hband)
    _ ≤ (Ioc i j).card := card_image_le
    _ = j - i := by simp

/-- The original concentration theorem pays only for exponents in the
physical annulus; the cap is required only at actually occupied horizons. -/
theorem annular_concentration {b : ℕ → ℕ} (code : Consistent b)
    (E : Finset (ℕ × ℕ)) (D i j p q U : ℕ)
    (hmarks : ∀ e ∈ E, Mark b e.1 ∧ Mark b e.2 ∧ e.1 < e.2)
    (hband : ∀ e ∈ E, 4 ^ i < e.2 ∧ e.2 ≤ 4 ^ j)
    (hmean : ∀ N ∈ occupied E, endpointMass b N ≤ U * N)
    (hp : p ≤ q * U) :
    q * pairMass E (proxyWeight D) ≤ 4 * D ^ 2 *
      (p * (j - i) + (q * U - p) * (goodHorizons b E p q).card) := by
  have hcap : ∀ e ∈ E, e.2 ≤ 4 ^ j := fun e he => (hband e he).2
  exact (assigned_four_power_concentration code E D j p q U
    hmarks hcap hmean hp).trans
      (Nat.mul_le_mul_left _ (Nat.add_le_add_right
        (Nat.mul_le_mul_left p (occupied_card_le_width E i j hband)) _))

-- The original c022 membership calculation is repeated here because its
-- declaration in SeparatedHorizonCountC022 is private.
private theorem separated_pair_mem {I P : Finset ℕ} {R : ℕ → Finset ℕ}
    {K A : ℕ} {e : ℕ × ℕ} (he : e ∈ separated I P R K A) :
    e.1 ∈ P ∧ e.2 ∈ P ∧ e.1 < e.2 := by
  have hinc := (mem_filter.mp (mem_filter.mp he).1).1
  obtain ⟨hprod, hlt⟩ := mem_filter.mp hinc
  obtain ⟨ha, hc⟩ := mem_product.mp hprod
  exact ⟨ha, hc, hlt⟩

/-- Separated low pairs inherit the exact occupied-horizon budget from
their low marked support. No remote count or desired mass is assumed. -/
theorem separated_annular_concentration {b : ℕ → ℕ} (code : Consistent b)
    (I P : Finset ℕ) (R : ℕ → Finset ℕ) (K A D i j p q U : ℕ)
    (hP : ∀ a ∈ P, Mark b a)
    (hband : ∀ a ∈ P, 4 ^ i < a ∧ a ≤ 4 ^ j)
    (hmean : ∀ N ∈ occupied (separated I P R K A), endpointMass b N ≤ U * N)
    (hp : p ≤ q * U) :
    q * mass I P R (proxyWeight D) K A ≤ 4 * D ^ 2 *
      (p * (j - i) +
        (q * U - p) * (goodHorizons b (separated I P R K A) p q).card) := by
  have hmarks : ∀ e ∈ separated I P R K A,
      Mark b e.1 ∧ Mark b e.2 ∧ e.1 < e.2 := by
    intro e he
    obtain ⟨ha, hc, hlt⟩ := separated_pair_mem he
    exact ⟨hP _ ha, hP _ hc, hlt⟩
  have hwindow : ∀ e ∈ separated I P R K A,
      4 ^ i < e.2 ∧ e.2 ≤ 4 ^ j :=
    fun e he => hband e.2 (separated_pair_mem he).2.1
  rw [← pairMass_separated]
  exact annular_concentration code (separated I P R K A) D i j p q U
    hmarks hwindow hmean hp

/-- The strict finite separated-pair test with the annular charge forces
at least `r` good occupied horizons. Its numerical variables and pair budget
are exactly those of the original criterion; only `p * (j - i)` is used
instead of a global prefix charge. No division by threshold parameters is
needed, so all permitted zero cases remain included. -/
theorem force_annular_good_horizons {b : ℕ → ℕ} (code : Consistent b)
    (I P : Finset ℕ) (R : ℕ → Finset ℕ)
    (K A D i j p q U r Q n V L W F Z : ℕ)
    (hP : ∀ a ∈ P, Mark b a)
    (hband : ∀ a ∈ P, 4 ^ i < a ∧ a ≤ 4 ^ j)
    (hmean : ∀ N ∈ occupied (separated I P R K A), endpointMass b N ≤ U * N)
    (hp : p ≤ q * U)
    (hbudget : W ^ 2 * Z ≤
      budget Q K n V L W F (mass I P R (proxyWeight D) K A))
    (hslack : Q * (q * ((n + 2 * K) * V + 2 * (n + K) * K * L ^ 2 +
      4 * K * (W * F)) +
        16 * K * D ^ 2 * (p * (j - i) + (q * U - p) * (r - 1))) <
          q * (W ^ 2 * Z)) :
    r ≤ (goodHorizons b (separated I P R K A) p q).card := by
  apply Nat.le_of_not_gt
  intro hlt
  have hcount : (goodHorizons b (separated I P R K A) p q).card ≤ r - 1 := by
    omega
  have hm := separated_annular_concentration code I P R K A D i j p q U
    hP hband hmean hp
  have hM : q * mass I P R (proxyWeight D) K A ≤ 4 * D ^ 2 *
      (p * (j - i) + (q * U - p) * (r - 1)) := hm.trans
    (Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.mul_le_mul_left _ hcount) _))
  exact (Nat.not_le_of_gt hslack) ((Nat.mul_le_mul_left q hbudget).trans
    (scaled_budget_le hM))

end LowAnnulus026b
