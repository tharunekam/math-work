import lemmas.HorizonPairCapacityC022

/-!
# Endpoint capacity in a multiplicative neighborhood

Session sess-20261210-0111-c022. In the weighted incidence framework of
6b31, e7c4 and polarized-9c42, the W96 and 3727 endpoint criterion controls
each forward neighborhood directly. The assignment and concentration
theorems of cca8 count only horizons reached by an upper endpoint in this
neighborhood. The resulting square bound needs no prefix-count estimate.
-/

namespace LocalHorizonCapacityC022

open Finset EndpointGapInvolution AssignedProxyWeightCCA8 AssignedHorizonMassCCA8
  AssignedHorizonConcentrationCCA8 WeightedSidonCollisionC022 HorizonPairCapacityC022

/-- All assigned indices from the interval `(a, 4^s a]` belong to an
inclusive interval of `s + 1` consecutive exponents. -/
theorem local_horizon_index {a c s : ℕ} (ha : 0 < a) (hac : a < c)
    (hc : c ≤ 4 ^ s * a) :
    horizonIndex c ∈ Icc (horizonIndex a) (horizonIndex a + s) := by
  have hcpos := ha.trans hac
  refine mem_Icc.mpr ⟨(horizon_index_le_and_dvd ha
    (hac.le.trans (horizon_index_bounds c hcpos).1)).1, ?_⟩
  have hupper : c ≤ 4 ^ (horizonIndex a + s) := by
    rw [pow_add, Nat.mul_comm]
    exact hc.trans (Nat.mul_le_mul_left _ (horizon_index_bounds a ha).1)
  exact (horizon_index_le_and_dvd hcpos hupper).1

/-- The occupied powers of four of any such family of upper endpoints
number at most `s + 1`, regardless of the total number of pairs. -/
theorem local_occupied_card (E : Finset (ℕ × ℕ)) (a s : ℕ) (ha : 0 < a)
    (hwindow : ∀ e ∈ E, a < e.2 ∧ e.2 ≤ 4 ^ s * a) :
    (occupied E).card ≤ s + 1 := by
  let T := Icc (horizonIndex a) (horizonIndex a + s)
  have hsub : occupied E ⊆ T.image (fun j : ℕ => (4 : ℕ) ^ j) := by
    intro N hN
    obtain ⟨e, he, rfl⟩ := mem_image.mp hN
    obtain ⟨hac, hc⟩ := hwindow e he
    exact mem_image.mpr ⟨horizonIndex e.2, local_horizon_index ha hac hc, rfl⟩
  have hsize : T.card = s + 1 := by
    unfold T
    rw [Nat.card_Icc]
    omega
  exact (card_le_card hsub).trans (card_image_le.trans (le_of_eq hsize))

/-- All increasing pairs from a local window charge at most `s + 1`
horizons. The mean bound is needed only on the occupied powers of four. -/
theorem local_pair_capacity {b : ℕ → ℕ} (code : Consistent b)
    (S : Finset ℕ) (a D J s U : ℕ) (ha : 0 < a)
    (hS : ∀ c ∈ S, Mark b c) (hcap : ∀ c ∈ S, c ≤ 4 ^ J)
    (hwindow : ∀ c ∈ S, a < c ∧ c ≤ 4 ^ s * a)
    (hmean : ∀ N ∈ occupied (incPairs S), endpointMass b N ≤ U * N) :
    pairMass (incPairs S) (proxyWeight D) ≤ 4 * D ^ 2 * U * (s + 1) := by
  have ends (e : ℕ × ℕ) (he : e ∈ incPairs S) :
      e.1 ∈ S ∧ e.2 ∈ S ∧ e.1 < e.2 := by
    obtain ⟨hprod, hlt⟩ := mem_filter.mp he
    obtain ⟨hx, hy⟩ := mem_product.mp hprod
    exact ⟨hx, hy, hlt⟩
  have marks (e : ℕ × ℕ) (he : e ∈ incPairs S) :
      Mark b e.1 ∧ Mark b e.2 ∧ e.1 < e.2 :=
    ⟨hS _ (ends e he).1, hS _ (ends e he).2.1, (ends e he).2.2⟩
  have cap (e : ℕ × ℕ) (he : e ∈ incPairs S) : e.2 ≤ 4 ^ J :=
    hcap _ (ends e he).2.1
  have hraw := assigned_four_power_concentration code (incPairs S) D J U 1 U
    marks cap hmean (by simp)
  have hcount := local_occupied_card (incPairs S) a s ha
    (fun e he => hwindow _ (ends e he).2.1)
  calc
    _ ≤ 4 * D ^ 2 * U * (occupied (incPairs S)).card := by
      simpa [Nat.mul_assoc] using hraw
    _ ≤ 4 * D ^ 2 * U * (s + 1) := Nat.mul_le_mul_left _ hcount

/-- The forward-neighborhood proxy sum has a quadratic bound depending on
the width `s` of the neighborhood, even when the global horizon is larger. -/
theorem forward_square_capacity {b : ℕ → ℕ} (code : Consistent b)
    (P : Finset ℕ) (D J s U : ℕ) (hP : ∀ a ∈ P, Mark b a)
    (hcap : ∀ a ∈ P, a ≤ 4 ^ J)
    (hmean : ∀ j ≤ J, endpointMass b (4 ^ j) ≤ U * 4 ^ j) :
    ∀ a ∈ P, (∑ c ∈ P with a < c ∧ c ≤ 4 ^ s * a, proxyWeight D c) ^ 2 ≤
      D * (∑ c ∈ P with a < c ∧ c ≤ 4 ^ s * a, proxyWeight D c) +
        8 * D ^ 2 * U * (s + 1) := by
  intro a ha
  let S := P.filter fun c => a < c ∧ c ≤ 4 ^ s * a
  have hapos : 0 < a := by
    obtain ⟨d, hd, hbd, hm⟩ := hP a ha
    rcases hm with rfl | rfl <;> omega
  have hwindow (c : ℕ) (hc : c ∈ S) : a < c ∧ c ≤ 4 ^ s * a := (mem_filter.mp hc).2
  have hpos (c : ℕ) (hc : c ∈ S) : 0 < c := hapos.trans (hwindow c hc).1
  have hS (c : ℕ) (hc : c ∈ S) : Mark b c := hP c (mem_filter.mp hc).1
  have hbound (c : ℕ) (hc : c ∈ S) : c ≤ 4 ^ J := hcap c (mem_filter.mp hc).1
  have hocc : ∀ N ∈ occupied (incPairs S), endpointMass b N ≤ U * N := by
    intro N hN
    obtain ⟨e, he, rfl⟩ := mem_image.mp hN
    have hc := (mem_product.mp (mem_filter.mp he).1).2
    exact hmean _ (horizon_index_le_and_dvd (hpos _ hc) (hbound _ hc)).1
  have hpairs := local_pair_capacity code S a D J s U hapos hS hbound hwindow hocc
  rw [sum_square_eq]
  refine Nat.add_le_add (proxy_diagonal_le S D hpos) ?_
  exact (Nat.mul_le_mul_left 2 hpairs).trans (le_of_eq (by ring))

end LocalHorizonCapacityC022

#print axioms LocalHorizonCapacityC022.local_horizon_index
#print axioms LocalHorizonCapacityC022.local_occupied_card
#print axioms LocalHorizonCapacityC022.local_pair_capacity
#print axioms LocalHorizonCapacityC022.forward_square_capacity
