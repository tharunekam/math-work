import W34ResidualInterval
import W34TripleOrderings

/-!
# Four positive and two negative integer summands

The outer ordered pair fixes two positive summands. Its residual shift selects
an ordered four-sum fiber. A sum of three positives determines their multiset,
which bounds the number of residuals lying in the difference set.
-/

open scoped BigOperators

namespace W34FourTwoInterval

open W34Signed W34Difference W34R4Interval W34TripleOrderings W34ResidualInterval

def residual (t : ℤ) (p : ℕ × ℕ) : ℤ := t - (p.1 : ℤ) - (p.2 : ℤ)

def fourTwoFiber (A : Finset ℕ) (t : ℤ) : Finset W34Energy.Six :=
  (A ×ˢ A).sigma (fun p : ℕ × ℕ => quadFiber A (residual t p))

def fourTwo (A : Finset ℕ) (t : ℤ) : ℕ := (fourTwoFiber A t).card

theorem mem_fourTwoFiber {A : Finset ℕ} {t : ℤ} {p : W34Energy.Six} :
    p ∈ fourTwoFiber A t ↔ p.1.1 ∈ A ∧ p.1.2 ∈ A ∧
      p.2.1.1 ∈ A ∧ p.2.1.2 ∈ A ∧ p.2.2.1 ∈ A ∧ p.2.2.2 ∈ A ∧
      (p.1.1 : ℤ) + p.1.2 + p.2.1.1 + p.2.1.2 - p.2.2.1 - p.2.2.2 = t := by
  simp only [fourTwoFiber, Finset.mem_sigma, Finset.mem_product, mem_quadFiber, residual]
  constructor
  · rintro ⟨⟨ha, hb⟩, hc, hd, hu, hv, hval⟩
    exact ⟨ha, hb, hc, hd, hu, hv, by omega⟩
  · rintro ⟨ha, hb, hc, hd, hu, hv, hval⟩
    exact ⟨⟨ha, hb⟩, hc, hd, hu, hv, by omega⟩

theorem fourTwo_eq_sum (A : Finset ℕ) (t : ℤ) :
    fourTwo A t = ∑ p ∈ A ×ˢ A, r4 A (residual t p) := by
  simp only [fourTwo, fourTwoFiber, Finset.card_sigma, r4]

theorem exceptional_pairs_subset (A : Finset ℕ) (t : ℤ) :
    (A ×ˢ A).filter (fun p => residual t p ∈ differenceSet A) ⊆
      A.biUnion (fun v => (sumTripleFiber A (t + (v : ℤ))).image
        (fun z : OrderedTriple => z.1)) := by
  rintro ⟨a, b⟩ hp
  rcases Finset.mem_filter.mp hp with ⟨hpA, hdiff⟩
  rcases Finset.mem_product.mp hpA with ⟨ha, hb⟩
  rcases mem_differenceSet.mp hdiff with ⟨u, hu, v, hv, hs⟩
  change (u : ℤ) - v = t - a - b at hs
  apply Finset.mem_biUnion.mpr
  refine ⟨v, hv, Finset.mem_image.mpr ⟨((a, b), u), ?_, rfl⟩⟩
  refine mem_sumTripleFiber.mpr ⟨ha, hb, hu, ?_⟩
  change (a : ℤ) + b + u = t + v
  omega

theorem card_exceptional_pairs {A : Finset ℕ} (hB3 : IsB3 A) (t : ℤ) :
    ((A ×ˢ A).filter (fun p => residual t p ∈ differenceSet A)).card ≤ 6 * A.card := by
  calc
    _ ≤ _ := Finset.card_le_card (exceptional_pairs_subset A t)
    _ ≤ ∑ v ∈ A, ((sumTripleFiber A (t + (v : ℤ))).image
          (fun z : OrderedTriple => z.1)).card := Finset.card_biUnion_le
    _ ≤ ∑ _v ∈ A, 6 := by
      apply Finset.sum_le_sum
      intro v hv
      exact Finset.card_image_le.trans (card_sumTripleFiber_le_six hB3 _)
    _ = A.card * 6 := Finset.sum_const_nat (fun _ _ => rfl)
    _ = _ := Nat.mul_comm _ _

theorem card_zero_pairs {A : Finset ℕ} (hB3 : IsB3 A) (t : ℤ) :
    ((A ×ˢ A).filter (fun p => residual t p = 0)).card ≤ 2 := by
  let Z := (A ×ˢ A).filter (fun p => residual t p = 0)
  by_cases hZ : Z.Nonempty
  · rcases hZ with ⟨⟨a, b⟩, hab⟩
    rcases Finset.mem_filter.mp hab with ⟨hp, hz⟩
    rcases Finset.mem_product.mp hp with ⟨ha, hb⟩
    change t - (a : ℤ) - b = 0 at hz
    have hsub : Z ⊆ {(a, b), (b, a)} := by
      rintro ⟨u, v⟩ huv
      rcases Finset.mem_filter.mp huv with ⟨hq, hqz⟩
      rcases Finset.mem_product.mp hq with ⟨hu, hv⟩
      change t - (u : ℤ) - v = 0 at hqz
      have heq : u + v = a + b := by omega
      rcases pair_eq_cases (pair_sum_unique hB3 hu hv ha hb heq) with h | h
      · exact Finset.mem_insert.mpr (Or.inl (Prod.ext h.1 h.2))
      · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (Prod.ext h.1 h.2)))
    exact (Finset.card_le_card hsub).trans Finset.card_le_two
  · have hzero : ¬ 0 < Z.card := fun h => hZ (Finset.card_pos.mp h)
    change Z.card ≤ 2
    omega

/-- Uniform finite interval bound, with all ordered repetitions included. -/
theorem fourTwo_interval_bound
    {A : Finset ℕ} (hB3 : IsB3 A) (L U : ℝ) (hLU : L < U)
    (hpos : ∀ x ∈ A, L ≤ (x : ℝ) ∧ (x : ℝ) ≤ U) (t : ℤ) :
    (fourTwo A t : ℝ) ≤
      (∑ p ∈ A ×ˢ A, kernel (A.card : ℝ) (U - L) (residual t p)) +
        28 * (A.card : ℝ) ^ 2 := by
  have hsum : (fourTwo A t : ℝ) = ∑ p ∈ A ×ˢ A, (r4 A (residual t p) : ℝ) := by
    exact_mod_cast fourTwo_eq_sum A t
  have hE : (((A ×ˢ A).filter (fun p => residual t p ∈ differenceSet A)).card : ℝ) ≤
      6 * (A.card : ℝ) := by
    exact_mod_cast card_exceptional_pairs hB3 t
  have hZ : (((A ×ˢ A).filter (fun p => residual t p = 0)).card : ℝ) ≤ 2 := by
    exact_mod_cast card_zero_pairs hB3 t
  have hE' := mul_le_mul_of_nonneg_left hE (show 0 ≤ 4 * (A.card : ℝ) by positivity)
  have hZ' := mul_le_mul_of_nonneg_left hZ (show 0 ≤ 2 * (A.card : ℝ) ^ 2 by positivity)
  have hb := weighted_r4_family hB3 L U hLU hpos (A ×ˢ A) (residual t)
  rw [hsum]
  nlinarith

end W34FourTwoInterval
