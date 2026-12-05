import Mathlib

/-! Exact inclusion counts for a uniformly chosen fixed-size set of directions.
All identities use natural numbers, also when the sample size is zero or the
family of samples is empty. The labels may repeat a support. -/

open scoped BigOperators

namespace MathFleet.W58.UniformDirections

variable {I L : Type*} [DecidableEq I]

/-- Total weight of labels whose required directions are all selected. -/
def selected (labels : Finset L) (support : L → Finset I) (weight : L → ℕ)
    (s : Finset I) : ℕ :=
  ∑ e ∈ labels, if support e ⊆ s then weight e else 0

/-- Count incidences between fixed-size samples and a weighted uniform family
of supports. The factors count the possible supports and the possible samples. -/
theorem weighted_incidence (d : Finset I) (labels : Finset L) (support : L → Finset I)
    (weight : L → ℕ) (m k : ℕ)
    (h : ∀ e ∈ labels, support e ⊆ d ∧ (support e).card = m) :
    d.card.choose m * (∑ s ∈ d.powersetCard k, selected labels support weight s) =
      d.card.choose k * k.choose m * ∑ e ∈ labels, weight e := by
  classical
  by_cases hmk : m ≤ k
  · have row (e : L) (he : e ∈ labels) :
        (∑ s ∈ d.powersetCard k, if support e ⊆ s then weight e else 0) =
          (d.card - m).choose (k - m) * weight e := by
      obtain ⟨hsub, hcard⟩ := h e he
      have hc := Finset.card_filter_powersetCard_subset (support e) d k hsub (by omega)
      rw [hcard] at hc
      rw [← Finset.sum_filter (s := d.powersetCard k) (fun s => support e ⊆ s)
          (fun _ => weight e), Finset.sum_const, Nat.nsmul_eq_mul, hc]
    have hsum : (∑ s ∈ d.powersetCard k, selected labels support weight s) =
        (d.card - m).choose (k - m) * ∑ e ∈ labels, weight e := by
      calc
        _ = ∑ e ∈ labels, ∑ s ∈ d.powersetCard k,
            if support e ⊆ s then weight e else 0 := Finset.sum_comm
        _ = ∑ e ∈ labels, (d.card - m).choose (k - m) * weight e :=
          Finset.sum_congr rfl row
        _ = _ := (Finset.mul_sum ..).symm
    rw [hsum, ← Nat.mul_assoc, ← Nat.choose_mul hmk]
  · have hzero (s : Finset I) (hs : s ∈ d.powersetCard k) :
        selected labels support weight s = 0 := by
      apply Finset.sum_eq_zero
      intro e he
      apply if_neg
      intro hsub
      have hle := Finset.card_le_card hsub
      rw [(h e he).2, (Finset.mem_powersetCard.mp hs).2] at hle
      exact hmk hle
    rw [Finset.sum_eq_zero hzero, Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hmk)]
    simp

/-- Selecting k of n directions retains exactly the fraction k/n of all
one-direction weight after averaging, expressed without division. -/
theorem vertex_incidence (d : Finset I) (weight : I → ℕ) (k : ℕ) :
    d.card * (∑ s ∈ d.powersetCard k, ∑ i ∈ d, if i ∈ s then weight i else 0) =
      d.card.choose k * k * ∑ i ∈ d, weight i := by
  classical
  simpa [selected] using
    (weighted_incidence d d (fun i => {i}) weight 1 k (fun i hi => by simp [hi]))

private theorem two_choose (n : ℕ) : n * (n - 1) = 2 * n.choose 2 := by
  calc
    _ = n.descFactorial 2 := by simp [Nat.descFactorial, Nat.mul_comm]
    _ = _ := by simpa using Nat.descFactorial_eq_factorial_mul_choose n 2

/-- A labelled pair with distinct ends contributes exactly the fraction
k(k-1)/(n(n-1)) of its weight. Labels permit oriented pairs and multiplicities. -/
theorem pair_incidence (d : Finset I) (labels : Finset L) (u v : L → I)
    (weight : L → ℕ) (k : ℕ)
    (h : ∀ e ∈ labels, u e ∈ d ∧ v e ∈ d ∧ u e ≠ v e) :
    (d.card * (d.card - 1)) *
        (∑ s ∈ d.powersetCard k, ∑ e ∈ labels,
          if u e ∈ s ∧ v e ∈ s then weight e else 0) =
      d.card.choose k * (k * (k - 1)) * ∑ e ∈ labels, weight e := by
  classical
  have hs (e : L) (he : e ∈ labels) :
      ({u e, v e} : Finset I) ⊆ d ∧ ({u e, v e} : Finset I).card = 2 := by
    obtain ⟨hu, hv, huv⟩ := h e he
    exact ⟨Finset.insert_subset hu (Finset.singleton_subset_iff.mpr hv), Finset.card_pair huv⟩
  have hpair : d.card.choose 2 *
      (∑ s ∈ d.powersetCard k, ∑ e ∈ labels,
        if u e ∈ s ∧ v e ∈ s then weight e else 0) =
      d.card.choose k * k.choose 2 * ∑ e ∈ labels, weight e := by
    simpa only [selected, Finset.insert_subset_iff, Finset.singleton_subset_iff] using
      (weighted_incidence d labels (fun e => {u e, v e}) weight 2 k hs)
  rw [two_choose d.card, two_choose k]
  nlinarith only [hpair]

/-- Averaging a budget valid for every k-direction set removes the sample.
The fixed cost is paid once; the pair cost receives its two-direction factor. -/
theorem averaged_budget (d : Finset I) (labels : Finset L) (u v : L → I)
    (vertex : I → ℕ) (pair : L → ℕ) (k cost : ℕ) (hk : k ≤ d.card)
    (ends : ∀ e ∈ labels, u e ∈ d ∧ v e ∈ d ∧ u e ≠ v e)
    (localBudget : ∀ s ∈ d.powersetCard k,
      (∑ i ∈ d, if i ∈ s then vertex i else 0) ≤ cost +
      ∑ e ∈ labels, if u e ∈ s ∧ v e ∈ s then pair e else 0) :
    k * (d.card - 1) * (∑ i ∈ d, vertex i) ≤
      d.card * (d.card - 1) * cost + k * (k - 1) * ∑ e ∈ labels, pair e := by
  classical
  let family := d.powersetCard k
  let vertexSum (s : Finset I) := ∑ i ∈ d, if i ∈ s then vertex i else 0
  let pairSum (s : Finset I) :=
    ∑ e ∈ labels, if u e ∈ s ∧ v e ∈ s then pair e else 0
  have hf : family.card = d.card.choose k := Finset.card_powersetCard k d
  have hv : d.card * (∑ s ∈ family, vertexSum s) =
      d.card.choose k * k * ∑ i ∈ d, vertex i :=
    vertex_incidence d vertex k
  have hp : d.card * (d.card - 1) * (∑ s ∈ family, pairSum s) =
      d.card.choose k * (k * (k - 1)) * ∑ e ∈ labels, pair e :=
    pair_incidence d labels u v pair k ends
  have hsum : (∑ s ∈ family, vertexSum s) ≤
      d.card.choose k * cost + ∑ s ∈ family, pairSum s := by
    calc
      _ ≤ ∑ s ∈ family, (cost + pairSum s) := Finset.sum_le_sum localBudget
      _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_const, Nat.nsmul_eq_mul, hf]
  refine Nat.le_of_mul_le_mul_left (c := d.card.choose k) ?_ (Nat.choose_pos hk)
  calc
    _ = (d.card - 1) * (d.card * ∑ s ∈ family, vertexSum s) := by rw [hv]; ring
    _ ≤ (d.card - 1) * (d.card *
          (d.card.choose k * cost + ∑ s ∈ family, pairSum s)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hsum)
    _ = d.card.choose k * (d.card * (d.card - 1) * cost) +
          (d.card * (d.card - 1)) * (∑ s ∈ family, pairSum s) := by ring
    _ = _ := by rw [hp]; ring

#print axioms averaged_budget
#print axioms weighted_incidence
#print axioms vertex_incidence
#print axioms pair_incidence

end MathFleet.W58.UniformDirections
