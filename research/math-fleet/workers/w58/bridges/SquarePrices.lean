import CofinalBalance
import RegularPairs

/-! An unrestricted finite minimum for a nonnegative edge cost plus any
real multiple of the signed count of empty and opposite-only squares.
The objective uses the official edge count and rooted ordered face counts. -/

open Finset SimpleGraph
open scoped Classical BigOperators

namespace MathFleet.W58.SquarePrices
open MathFleet.W58.EmptySquare

noncomputable def vertexCost (n : ℕ) (a b : ℝ) (r : ℕ) : ℝ :=
  a*r + b*(2*(r : ℝ)-n)^2

noncomputable def price {n : ℕ} (a b : ℝ) (G : SimpleGraph (Fin n → Bool)) : ℝ :=
  2*a*(G.edgeSet.ncard : ℝ) + b*((emptyCount G : ℝ) - (oppositeCount G : ℝ))

theorem sum_vertexCost {n : ℕ} (a b : ℝ) (G : SimpleGraph (Fin n → Bool))
    (hg : G ≤ hypercube n) (hf : ¬cycleGraph 4 ⊑ G) :
    (∑ v, vertexCost n a b (G.degree v)) = price a b G + b*((2 : ℝ)^n*n) := by
  have hand : (∑ v : Fin n → Bool, (G.degree v : ℝ)) = 2 * (G.edgeSet.ncard : ℝ) := by
    exact_mod_cast OMA.R_Erdos86_erdos_86_R2.sum_degree_eq_twice_ncard G
  have moment : (∑ v : Fin n → Bool, (2*(G.degree v : ℝ)-(n : ℝ))^2) =
      (2 : ℝ)^n*n + (emptyCount G : ℝ) - (oppositeCount G : ℝ) := by
    exact_mod_cast signed_degree_moment G hg hf
  simp only [vertexCost, Finset.sum_add_distrib, ← Finset.mul_sum, hand, moment, price]
  ring

/-- Exact error in the integer secant at any pair of consecutive degrees. -/
theorem fixed_edge_slack {n : ℕ} (G : SimpleGraph (Fin n → Bool))
    (hg : G ≤ hypercube n) (hf : ¬cycleGraph 4 ⊑ G) (t : ℤ) :
    (emptyCount G : ℤ) - (oppositeCount G : ℤ) =
      (2 : ℤ)^n * ((2*t-n)^2 - n) +
      4*(2*t+1-n)*(2*(G.edgeSet.ncard : ℤ) - (2 : ℤ)^n*t) +
      4 * ∑ v : Fin n → Bool, ((G.degree v : ℤ)-t)*((G.degree v : ℤ)-t-1) := by
  have h := signed_degree_moment G hg hf
  have hand : (∑ v : Fin n → Bool, (G.degree v : ℤ)) = 2 * (G.edgeSet.ncard : ℤ) := by
    exact_mod_cast OMA.R_Erdos86_erdos_86_R2.sum_degree_eq_twice_ncard G
  have order : Fintype.card (Fin n → Bool) = 2^n := by simp [Fintype.card_pi]
  have expand (j : ℤ) : (2*j-n)^2 =
      (2*t-n)^2 + 4*(2*t+1-n)*(j-t) + 4*((j-t)*(j-t-1)) := by ring
  have reindex : (∑ v : Fin n → Bool, (2*(G.degree v : ℤ)-n)^2) =
      ∑ v : Fin n → Bool, ((2*t-n)^2 + 4*(2*t+1-n)*((G.degree v : ℤ)-t) +
        4*(((G.degree v : ℤ)-t)*((G.degree v : ℤ)-t-1))) :=
    Finset.sum_congr rfl (fun v _ => expand (G.degree v : ℤ))
  rw [reindex] at h
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    order, Nat.cast_pow, Nat.cast_ofNat, hand] at h
  linear_combination -h

/-- An edge-count optimum reaches the degree-only bound exactly when all
its degrees lie at the two endpoints of the integer secant. -/
theorem secant_equality_iff {n : ℕ} (G : SimpleGraph (Fin n → Bool))
    (hg : G ≤ hypercube n) (hf : ¬cycleGraph 4 ⊑ G) (t : ℤ) :
    (emptyCount G : ℤ) - (oppositeCount G : ℤ) =
        (2 : ℤ)^n * ((2*t-n)^2-n) +
        4*(2*t+1-n)*(2*(G.edgeSet.ncard : ℤ)-(2 : ℤ)^n*t)
      ↔ ∀ v, (G.degree v : ℤ) = t ∨ (G.degree v : ℤ) = t+1 := by
  let cost (v : Fin n → Bool) := ((G.degree v : ℤ)-t)*((G.degree v : ℤ)-t-1)
  have nonneg (v : Fin n → Bool) : 0 ≤ cost v := by
    dsimp [cost]
    by_cases hv : (G.degree v : ℤ) ≤ t
    · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
    · exact mul_nonneg (by omega) (by omega)
  have h := fixed_edge_slack G hg hf t
  change _ = _ + 4 * ∑ v, cost v at h
  constructor
  · intro he v
    have hz : (∑ w, cost w) = 0 := by linarith only [h, he]
    have hv := Finset.single_le_sum (f := cost) (fun w _ => nonneg w) (Finset.mem_univ v)
    have hzero : cost v = 0 := by rw [hz] at hv; exact le_antisymm hv (nonneg v)
    rcases mul_eq_zero.mp hzero with h0 | h1
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)
  · intro hd
    have hz : ∀ v, cost v = 0 := by
      intro v
      rcases hd v with hv | hv <;> simp [cost, hv]
    simpa only [hz, Finset.sum_const_zero, mul_zero, add_zero] using h

private theorem lower_half (n : ℕ) (a b : ℝ) (ha : 0 ≤ a) (j : ℕ) (hj : j ≤ n) :
    ∃ k, 2*k ≤ n ∧ vertexCost n a b k ≤ vertexCost n a b j := by
  by_cases h : 2*j ≤ n
  · exact ⟨j,h,le_rfl⟩
  refine ⟨n-j, by omega, ?_⟩
  have href : 2*((n-j : ℕ) : ℝ)-(n : ℝ) = -(2*(j : ℝ)-n) := by
    rw [Nat.cast_sub hj]
    ring
  have hsmall : ((n-j : ℕ) : ℝ) ≤ (j : ℝ) := by
    exact_mod_cast (show n-j ≤ j by omega)
  unfold vertexCost
  rw [href, neg_sq]
  exact add_le_add_right (mul_le_mul_of_nonneg_left hsmall ha) _

/-- An explicit regular graph realizes the best scalar degree cost, and
minimizes the graph price among all square-free subgraphs of the cube. -/
theorem exact_minimum (n : ℕ) (a b : ℝ) (ha : 0 ≤ a) :
    ∃ d : ℕ, 2*d ≤ n ∧ (∀ j : ℕ, j ≤ n → vertexCost n a b d ≤ vertexCost n a b j) ∧
      ∃ M : SimpleGraph (Fin n → Bool), M ≤ hypercube n ∧ (¬cycleGraph 4 ⊑ M) ∧
        (∀ v, M.degree v = d) ∧ ∀ G : SimpleGraph (Fin n → Bool),
          G ≤ hypercube n → (¬cycleGraph 4 ⊑ G) → price a b M ≤ price a b G := by
  classical
  let s := Finset.range (n/2+1)
  have hs : s.Nonempty := ⟨0, Finset.mem_range.mpr (by omega)⟩
  obtain ⟨d, hd, hmin⟩ := s.exists_min_image (vertexCost n a b) hs
  have hd' : d < n/2+1 := Finset.mem_range.mp hd
  have hd2 : 2*d ≤ n := by omega
  have best (j : ℕ) (hj : j ≤ n) : vertexCost n a b d ≤ vertexCost n a b j := by
    obtain ⟨k,hk,hkj⟩ := lower_half n a b ha j hj
    exact (hmin k (Finset.mem_range.mpr (by omega))).trans hkj
  obtain ⟨M,hM,hf,hr⟩ := MathFleet.W58.RegularPairs.exists_regular n d hd2
  refine ⟨d,hd2,best,M,hM,hf,hr,?_⟩
  intro G hg hfree
  have hdeg (v : Fin n → Bool) : G.degree v ≤ n := by
    rw [OMA.R_Erdos86_erdos_86_R2.degree_eq_card_flip G hg v]
    exact (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq (by simp)
  have hsum : (∑ v : Fin n → Bool, vertexCost n a b (M.degree v)) ≤
      ∑ v : Fin n → Bool, vertexCost n a b (G.degree v) := by
    apply Finset.sum_le_sum
    intro v _
    rw [hr v]
    exact best _ (hdeg v)
  rw [sum_vertexCost _ _ _ hM hf, sum_vertexCost _ _ _ hg hfree] at hsum
  linarith only [hsum]

#print axioms sum_vertexCost
#print axioms fixed_edge_slack
#print axioms secant_equality_iff
#print axioms exact_minimum
end MathFleet.W58.SquarePrices
