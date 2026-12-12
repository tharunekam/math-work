import lemmas.SeparatedHorizonCountC022

/-!
# Capacity of all increasing low pairs at bounded endpoint means

Session sess-20261210-0111-c022. Apply the original-gap assignment and
concentration of cca8 to all increasing pairs of marked points. The endpoint
criterion follows W96 and session 3727. The weighted incidence framework
is due to 6b31, e7c4 and polarized-9c42, with finite counting results by c022.

The resulting upper bound is finite. It requires the stated cap on the
endpoint means and applies to every choice of the proxy scale.
-/

namespace HorizonPairCapacityC022

open Finset EndpointGapInvolution AssignedProxyWeightCCA8 AssignedHorizonMassCCA8
  AssignedHorizonConcentrationCCA8 WeightedSidonCollisionC022

/-- The square counts each diagonal term once and each increasing pair twice. -/
theorem sum_square_eq (P : Finset ℕ) (w : ℕ → ℕ) :
    (∑ a ∈ P, w a) ^ 2 = (∑ a ∈ P, w a ^ 2) + 2 * pairMass (incPairs P) w := by
  rw [pow_two, sum_mul_sum]
  simpa [WeightedFiberCauchyC022.collisionWeight, pairMass, incPairs, sum_filter,
    sum_product] using WeightedFiberCauchyC022.same_fiber_sum_eq_diagonal_add_twice
      P (fun _ => (0 : ℕ)) w

/-- Every positive mark has proxy at most the scale, bounding the diagonal. -/
theorem proxy_diagonal_le (P : Finset ℕ) (D : ℕ) (hpos : ∀ a ∈ P, 0 < a) :
    (∑ a ∈ P, (proxyWeight D a) ^ 2) ≤ D * (∑ a ∈ P, proxyWeight D a) := by
  rw [mul_sum]
  refine sum_le_sum fun a ha => ?_
  have hs : proxyWeight D a ^ 2 ≤ D ^ 2 := by
    calc
      _ = 1 * proxyWeight D a ^ 2 := (one_mul _).symm
      _ ≤ a * proxyWeight D a ^ 2 := Nat.mul_le_mul_right _ (hpos a ha)
      _ ≤ D ^ 2 := proxy_weight_upper D a
  have hw := (Nat.pow_le_pow_iff_left (n := 2) (by decide)).mp hs
  rw [pow_two]
  exact Nat.mul_le_mul_right _ hw

/-- Charge each increasing pair to its original gap at the least power of
four reaching the upper endpoint. Taking the threshold equal to the cap
eliminates the good-horizon correction in the concentration inequality. -/
theorem proxy_pair_capacity {b : ℕ → ℕ} (code : Consistent b)
    (P : Finset ℕ) (D J U : ℕ) (hP : ∀ a ∈ P, Mark b a)
    (hcap : ∀ a ∈ P, a ≤ 4 ^ J)
    (hmean : ∀ j ≤ J, endpointMass b (4 ^ j) ≤ U * 4 ^ j) :
    pairMass (incPairs P) (proxyWeight D) ≤ 4 * D ^ 2 * U * (J + 1) := by
  have marks (e : ℕ × ℕ) (he : e ∈ incPairs P) :
      Mark b e.1 ∧ Mark b e.2 ∧ e.1 < e.2 := by
    obtain ⟨hprod, hlt⟩ := mem_filter.mp he
    obtain ⟨ha, hc⟩ := mem_product.mp hprod
    exact ⟨hP _ ha, hP _ hc, hlt⟩
  have cap (e : ℕ × ℕ) (he : e ∈ incPairs P) : e.2 ≤ 4 ^ J :=
    hcap _ (mem_product.mp (mem_filter.mp he).1).2
  have pos (e : ℕ × ℕ) (he : e ∈ incPairs P) : 0 < e.2 :=
    Nat.lt_of_le_of_lt (Nat.zero_le _) (marks e he).2.2
  have hocc : ∀ N ∈ occupied (incPairs P), endpointMass b N ≤ U * N := by
    intro N hN
    obtain ⟨e, he, rfl⟩ := mem_image.mp hN
    exact hmean _ (horizon_index_le_and_dvd (pos e he) (cap e he)).1
  have hraw := assigned_four_power_concentration code (incPairs P) D J U 1 U
    marks cap hocc (by simp)
  have hcount := SeparatedHorizonCountC022.occupied_card_le (incPairs P) J pos cap
  calc
    _ ≤ 4 * D ^ 2 * U * (occupied (incPairs P)).card := by
      simpa [Nat.mul_assoc] using hraw
    _ ≤ 4 * D ^ 2 * U * (J + 1) := Nat.mul_le_mul_left _ hcount

/-- A cap on the original endpoint means controls the whole proxy square. -/
theorem proxy_square_capacity {b : ℕ → ℕ} (code : Consistent b)
    (P : Finset ℕ) (D J U : ℕ) (hP : ∀ a ∈ P, Mark b a)
    (hcap : ∀ a ∈ P, a ≤ 4 ^ J)
    (hmean : ∀ j ≤ J, endpointMass b (4 ^ j) ≤ U * 4 ^ j) :
    (∑ a ∈ P, proxyWeight D a) ^ 2 ≤
      D * (∑ a ∈ P, proxyWeight D a) + 8 * D ^ 2 * U * (J + 1) := by
  have hpos (a : ℕ) (ha : a ∈ P) : 0 < a := by
    obtain ⟨d, hd, hbd, hmark⟩ := hP a ha
    rcases hmark with rfl | rfl <;> omega
  rw [sum_square_eq]
  refine Nat.add_le_add (proxy_diagonal_le P D hpos) ?_
  exact (Nat.mul_le_mul_left 2
    (proxy_pair_capacity code P D J U hP hcap hmean)).trans (le_of_eq (by ring))

end HorizonPairCapacityC022

#print axioms HorizonPairCapacityC022.sum_square_eq
#print axioms HorizonPairCapacityC022.proxy_diagonal_le
#print axioms HorizonPairCapacityC022.proxy_pair_capacity
#print axioms HorizonPairCapacityC022.proxy_square_capacity
