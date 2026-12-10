import lemmas.ShortGapBudgetC022
import lemmas.AssignedHorizonMassCCA8

/-!
# Finite block and low-pair capacities

Session `sess-20261210-0111-c022`. This uses the marked-gap criterion of
W96 and 3727, the counting framework of 6b31, e7c4 and polarized-9c42, the
c022 tagged-gap and short-pair bounds, and the cca8 original-pair mass.
The bounds test the range of a finite sufficient condition for good
horizons. They do not imply an asymptotic endpoint estimate.
-/

namespace HorizonBlockCapacityC022

open Finset EndpointGapInvolution WeightedSidonCollisionC022

/-- The positive gaps of all tagged increasing pairs share a single interval.
The disjoint sets of marks recover the tags even if the enclosing windows
overlap. -/
theorem remote_pair_card_le {b : ℕ → ℕ} (code : Consistent b)
    (I : Finset ℕ) (R : ℕ → Finset ℕ) (B : ℕ → ℕ) (H : ℕ)
    (hR : ∀ i ∈ I, ∀ x ∈ R i, Mark b x)
    (hRbound : ∀ i ∈ I, ∀ x ∈ R i, B i < x ∧ x ≤ B i + H)
    (hdisjoint : ∀ i ∈ I, ∀ j ∈ I, ∀ x ∈ R i, x ∈ R j → i = j) :
    (remotePairs I R).card ≤ H := by
  have hinj : Set.InjOn gap (remotePairs I R : Set RemotePair) :=
    WeightedSidonBridgeC022.tagged_remote_gap_injOn code I R hR hdisjoint
  calc
    (remotePairs I R).card ≤ (Icc 1 H).card := by
      refine card_le_card_of_injOn gap ?_ hinj
      intro e he
      obtain ⟨hi, hpair⟩ := mem_sigma.mp he
      obtain ⟨hprod, hlt⟩ := mem_filter.mp hpair
      obtain ⟨hz, ht⟩ := mem_product.mp hprod
      have hlo := (hRbound e.1 hi e.2.1 hz).1
      have hhi := (hRbound e.1 hi e.2.2 ht).2
      exact mem_Icc.mpr ⟨Nat.sub_pos_of_lt hlt, show e.2.2 - e.2.1 ≤ H by omega⟩
    _ = H := by simp

private theorem square_count (m : ℕ) : m^2 = m + 2 * m.choose 2 := by
  induction m with
  | zero => decide
  | succ m ih =>
    calc
      m.succ^2 = m^2 + 2*m + 1 := by
        rw [Nat.succ_eq_add_one]
        ring
      _ = _ := by
        rw [ih, Nat.choose_succ_succ m 1, Nat.choose_one_right]
        ring

/-- The diagonal contributes the total population. Every off-diagonal pair
has two orderings and uses one of the common positive-gap labels. -/
theorem block_second_moment_le {b : ℕ → ℕ} (code : Consistent b)
    (I : Finset ℕ) (R : ℕ → Finset ℕ) (B : ℕ → ℕ) (H : ℕ)
    (hR : ∀ i ∈ I, ∀ x ∈ R i, Mark b x)
    (hRbound : ∀ i ∈ I, ∀ x ∈ R i, B i < x ∧ x ≤ B i + H)
    (hdisjoint : ∀ i ∈ I, ∀ j ∈ I, ∀ x ∈ R i, x ∈ R j → i = j) :
    (∑ i ∈ I, (R i).card^2) ≤ (∑ i ∈ I, (R i).card) + 2*H := by
  calc
    _ = (∑ i ∈ I, (R i).card) + 2 * (remotePairs I R).card := by
      simp only [remotePairs, card_sigma, incPairs, card_product_filter_lt,
        square_count, sum_add_distrib, mul_sum]
    _ ≤ _ := Nat.add_le_add_left (Nat.mul_le_mul_left 2
      (remote_pair_card_le code I R B H hR hRbound hdisjoint)) _

/-- Every increasing low pair has gap at most H. Its product weight is at
most M², and the ordered off-diagonal contribution counts it twice. -/
theorem low_pair_mass_le {b : ℕ → ℕ} (code : Consistent b)
    (P : Finset ℕ) (w : ℕ → ℕ) (H M : ℕ)
    (hP : ∀ a ∈ P, Mark b a) (hPbound : ∀ a ∈ P, a ≤ H)
    (hw : ∀ a ∈ P, w a ≤ M) :
    2 * AssignedHorizonMassCCA8.pairMass (incPairs P) w ≤ 2 * H * M^2 := by
  have hall : shortPairs P H = incPairs P := by
    apply filter_eq_self.mpr
    intro x hx
    have hc := (mem_product.mp (mem_filter.mp hx).1).2
    exact (Nat.sub_le x.2 x.1).trans (hPbound _ hc)
  have h := ShortGapBudgetC022.short_gap_budget code P w H M hP hw
  unfold lowShortWeight at h
  rw [hall] at h
  rw [Nat.mul_assoc]
  exact Nat.mul_le_mul_left 2 h

end HorizonBlockCapacityC022

#print axioms HorizonBlockCapacityC022.remote_pair_card_le
#print axioms HorizonBlockCapacityC022.block_second_moment_le
#print axioms HorizonBlockCapacityC022.low_pair_mass_le
