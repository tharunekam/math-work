import C4EdgeBound

/-! At least half the vertices of a four-cycle-free graph have degree at most
twice the integer square root of its order plus one. -/

namespace Erdos159Research

open Finset SimpleGraph

/-- Counting vertices as naturals, this states the half-order bound without division. -/
theorem card_le_twice_low_degree_card {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (h4 : ¬ (cycleGraph 4).IsContained G) :
    Fintype.card V ≤ 2 * (Finset.univ.filter
      (fun v : V => G.degree v ≤ 2 * Nat.sqrt (Fintype.card V) + 1)).card := by
  classical
  let n := Fintype.card V
  let low := Finset.univ.filter (fun v : V => G.degree v ≤ 2 * Nat.sqrt n + 1)
  let high := (Finset.univ : Finset V) \ low
  change n ≤ 2 * low.card
  by_cases hn : n = 0
  · omega
  have hsqrt : n < (Nat.sqrt n + 1) * (Nat.sqrt n + 1) :=
    Nat.sqrt_lt.mp (Nat.lt_succ_self (Nat.sqrt n))
  have large (v : V) (hv : v ∈ high) : 4 * n ≤ (G.degree v) ^ 2 := by
    have hvlow : v ∉ low := (Finset.mem_sdiff.mp hv).2
    have hdeg : 2 * (Nat.sqrt n + 1) ≤ G.degree v := by
      by_contra! h
      exact hvlow (Finset.mem_filter.mpr ⟨Finset.mem_univ v, by omega⟩)
    calc
      4 * n ≤ 4 * ((Nat.sqrt n + 1) * (Nat.sqrt n + 1)) :=
        Nat.mul_le_mul_left 4 hsqrt.le
      _ = (2 * (Nat.sqrt n + 1)) ^ 2 := by ring
      _ ≤ (G.degree v) ^ 2 := Nat.pow_le_pow_left hdeg 2
  have square_budget : (∑ v, (G.degree v) ^ 2) ≤ 2 * n ^ 2 :=
    degree_square_sum_le_twice_card_sq G ((not_cycleFour_contained_iff G).mp h4)
  have total : (2 * high.card) * (2 * n) ≤ n * (2 * n) := by
    calc
      (2 * high.card) * (2 * n) = high.card * (4 * n) := by ring
      _ = ∑ _v ∈ high, 4 * n := by simp
      _ ≤ ∑ v ∈ high, (G.degree v) ^ 2 := Finset.sum_le_sum large
      _ ≤ ∑ v, (G.degree v) ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ high)
          (fun _ _ _ => Nat.zero_le _)
      _ ≤ 2 * n ^ 2 := square_budget
      _ = n * (2 * n) := by ring
  have hhigh : 2 * high.card ≤ n :=
    Nat.le_of_mul_le_mul_right total (by omega)
  have split : high.card + low.card = n := by
    simpa only [high, n, Finset.card_univ] using
      (Finset.card_sdiff_add_card_eq_card (Finset.subset_univ low))
  omega

#print axioms Erdos159Research.card_le_twice_low_degree_card

end Erdos159Research
