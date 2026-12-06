import NoTwoDegree

/-! A sharp finite constraint on the degrees of any selected retained neighbors
of a cube vertex. Each pair of selected axes requires a missing opposite edge. -/

open Finset SimpleGraph
open scoped Classical BigOperators

noncomputable section

namespace MathFleet.W58.NeighborDegreeProfiles

open NoTwoDegree

def missing {n : ℕ} (H : SimpleGraph (Fin n → Bool)) (v : Fin n → Bool) (j : Fin n) : ℕ :=
  1 - edge H v j

theorem missing_plus_degree {n : ℕ} (H : SimpleGraph (Fin n → Bool))
    (hH : H ≤ hypercube n) (v : Fin n → Bool) :
    (∑ j, missing H v j) + H.degree v = n := by
  rw [← edge_sum H hH v, ← Finset.sum_add_distrib]
  calc
    _ = ∑ _j : Fin n, (1 : ℕ) := by
      apply Finset.sum_congr rfl
      intro j _
      have hj := edge_le_one H v j
      unfold missing
      omega
    _ = _ := by simp

private theorem off_diagonal_count {n : ℕ} (T : Finset (Fin n)) (i : Fin n) (hi : i ∈ T) :
    (∑ j ∈ T, if j ≠ i then (1 : ℕ) else 0) = T.card - 1 := by
  have hf : T.filter (fun j => j ≠ i) = T.erase i := by
    ext j
    simp [and_comm]
  rw [← Finset.card_filter, hf, Finset.card_erase_of_mem hi]

/-- Twice the number of pairs in a retained star subset is at most twice the
total missing-degree capacity of its retained neighbors. -/
theorem doubled_capacity {n : ℕ} (H : SimpleGraph (Fin n → Bool))
    (hH : H ≤ hypercube n) (hfree : ¬ cycleGraph 4 ⊑ H)
    (v : Fin n → Bool) (T : Finset (Fin n))
    (hT : ∀ i ∈ T, H.Adj v (flip v i)) :
    T.card * (T.card - 1) ≤ 2 * ∑ i ∈ T, (n - H.degree (flip v i)) := by
  let m (i j : Fin n) : ℕ := missing H (flip v i) j
  have pair (i : Fin n) (hi : i ∈ T) (j : Fin n) (hj : j ∈ T) :
      (if j ≠ i then (1 : ℕ) else 0) ≤ m i j + m j i := by
    by_cases hji : j = i
    · simp [hji]
    · rw [if_pos hji]
      have hf := face_le_three H hfree v (Ne.symm hji)
      have hi' := (edge_eq_one H v i).mpr (hT i hi)
      have hj' := (edge_eq_one H v j).mpr (hT j hj)
      unfold face at hf
      rw [hi', hj'] at hf
      change 1 ≤ (1 - edge H (flip v i) j) + (1 - edge H (flip v j) i)
      omega
  have hcount : (∑ i ∈ T, ∑ j ∈ T, if j ≠ i then (1 : ℕ) else 0) =
      T.card * (T.card - 1) := by
    calc
      _ = ∑ _i ∈ T, (T.card - 1) := Finset.sum_congr rfl (fun i hi => off_diagonal_count T i hi)
      _ = _ := by simp
  have hswap : (∑ i ∈ T, ∑ j ∈ T, m j i) = ∑ i ∈ T, ∑ j ∈ T, m i j := Finset.sum_comm
  have hbudget (i : Fin n) : (∑ j ∈ T, m i j) ≤ n - H.degree (flip v i) := by
    have ht : (∑ j ∈ T, m i j) ≤ ∑ j, m i j :=
      Finset.sum_le_sum_of_subset (Finset.subset_univ T)
    have ha : (∑ j, m i j) + H.degree (flip v i) = n := missing_plus_degree H hH _
    omega
  calc
    _ = ∑ i ∈ T, ∑ j ∈ T, if j ≠ i then (1 : ℕ) else 0 := hcount.symm
    _ ≤ ∑ i ∈ T, ∑ j ∈ T, (m i j + m j i) :=
      Finset.sum_le_sum (fun i hi => Finset.sum_le_sum (fun j hj => pair i hi j hj))
    _ = 2 * ∑ i ∈ T, ∑ j ∈ T, m i j := by
      simp only [Finset.sum_add_distrib]
      rw [hswap, two_mul]
    _ ≤ _ := Nat.mul_le_mul_left 2 (Finset.sum_le_sum (fun i _ => hbudget i))

theorem neighbor_capacity {n : ℕ} (H : SimpleGraph (Fin n → Bool))
    (hH : H ≤ hypercube n) (hfree : ¬ cycleGraph 4 ⊑ H)
    (v : Fin n → Bool) (T : Finset (Fin n))
    (hT : ∀ i ∈ T, H.Adj v (flip v i)) :
    T.card * (T.card - 1) / 2 ≤ ∑ i ∈ T, (n - H.degree (flip v i)) := by
  have h := doubled_capacity H hH hfree v T hT
  omega

theorem neighbor_majorization {n : ℕ} (H : SimpleGraph (Fin n → Bool))
    (hH : H ≤ hypercube n) (hfree : ¬ cycleGraph 4 ⊑ H)
    (v : Fin n → Bool) (T : Finset (Fin n))
    (hT : ∀ i ∈ T, H.Adj v (flip v i)) :
    2 * (∑ i ∈ T, H.degree (flip v i)) + T.card * (T.card - 1) ≤ 2 * (T.card * n) := by
  have h := doubled_capacity H hH hfree v T hT
  have hsum : (∑ i ∈ T, (n - H.degree (flip v i))) + (∑ i ∈ T, H.degree (flip v i)) =
      T.card * n := by
    rw [← Finset.sum_add_distrib]
    calc
      _ = ∑ _i ∈ T, n := by
        apply Finset.sum_congr rfl
        intro i _
        have hi := missing_plus_degree H hH (flip v i)
        omega
      _ = _ := by simp
  omega

/-- No vertex can have more than this many retained neighbors of degree at
least the threshold, whether or not the parity orientation is acyclic. -/
theorem high_neighbor_count {n : ℕ} (H : SimpleGraph (Fin n → Bool))
    (hH : H ≤ hypercube n) (hfree : ¬ cycleGraph 4 ⊑ H)
    (v : Fin n → Bool) (T : Finset (Fin n)) (a : ℕ)
    (hT : ∀ i ∈ T, H.Adj v (flip v i))
    (ha : ∀ i ∈ T, a ≤ H.degree (flip v i)) : T.card ≤ 2*(n-a)+1 := by
  have hcap := doubled_capacity H hH hfree v T hT
  have hbud : (∑ i ∈ T, (n - H.degree (flip v i))) ≤ T.card * (n-a) := by
    calc
      _ ≤ ∑ _i ∈ T, (n-a) := Finset.sum_le_sum (fun i hi => Nat.sub_le_sub_left (ha i hi) n)
      _ = _ := by simp
  by_cases hc : T.card = 0
  · simp [hc]
  · by_contra! hbad
    have hlt : 2*(n-a) < T.card - 1 := by omega
    have hmul := Nat.mul_lt_mul_of_pos_left hlt (Nat.pos_of_ne_zero hc)
    have hswap : T.card * (2*(n-a)) = 2 * (T.card * (n-a)) := by ring
    rw [hswap] at hmul
    omega

#print axioms high_neighbor_count
#print axioms missing_plus_degree
#print axioms doubled_capacity
#print axioms neighbor_capacity
#print axioms neighbor_majorization

end MathFleet.W58.NeighborDegreeProfiles
