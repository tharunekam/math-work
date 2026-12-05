import Support
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Erdos77Conference

open Erdos77Bounds Erdos77Moments Erdos77Deletion Erdos77Finite
open scoped BigOperators

variable {V : Type*} [Fintype V] [DecidableEq V]

def edgeSign (G : SimpleGraph V) [DecidableRel G.Adj] (i j : V) : ℤ :=
  if i = j then 0 else if G.Adj i j then 1 else -1

def completions (G : SimpleGraph V) [DecidableRel G.Adj] (i j : V) : Finset V :=
  if G.Adj i j then commonFinset G {i, j}
  else if Gᶜ.Adj i j then commonFinset Gᶜ {i, j} else ∅

def triangle (G : SimpleGraph V) [DecidableRel G.Adj] (i j k : V) : ℤ :=
  if k ∈ completions G i j then 1 else 0

def triples (f : V → V → V → ℤ) : ℤ := ∑ i, ∑ j, ∑ k, f i j k

private def delta (i j : V) : ℤ := if i = j then 1 else 0

omit [Fintype V] in
private theorem sign_symm (G : SimpleGraph V) [DecidableRel G.Adj] (i j : V) :
    edgeSign G j i = edgeSign G i j := by
  simp [edgeSign, eq_comm, SimpleGraph.adj_comm]

set_option maxHeartbeats 1500000 in
private theorem triangle_cell (G : SimpleGraph V) [DecidableRel G.Adj] (i j k : V) :
    4 * triangle G i j k + 2 * (delta i j + delta i k + delta j k) =
    1 + edgeSign G i j * edgeSign G i k + edgeSign G j i * edgeSign G j k +
      edgeSign G k i * edgeSign G k j + 5 * (delta i j * delta j k) := by
  rw [sign_symm G i j, sign_symm G i k, sign_symm G j k]
  by_cases e : i = j <;> by_cases f : i = k <;> by_cases g : j = k <;>
    by_cases a : G.Adj i j <;> by_cases b : G.Adj i k <;> by_cases c : G.Adj j k <;>
    subst_vars <;> first
    | (solve | simp_all [triangle, completions, edgeSign, delta, SimpleGraph.compl_adj, SimpleGraph.adj_comm, eq_comm])
    | (simp_all [triangle, completions, edgeSign, delta, SimpleGraph.compl_adj, SimpleGraph.adj_comm, eq_comm] <;> norm_num)

omit [DecidableEq V] in
private theorem triples_add (f g : V → V → V → ℤ) :
    triples (fun i j k => f i j k + g i j k) = triples f + triples g := by
  simp [triples, Finset.sum_add_distrib]

omit [DecidableEq V] in
private theorem triples_mul (c : ℤ) (f : V → V → V → ℤ) :
    triples (fun i j k => c * f i j k) = c * triples f := by
  simp [triples, Finset.mul_sum]

private theorem sum_delta (i : V) : ∑ j : V, delta i j = 1 := by
  simp [delta]

omit [DecidableEq V] in
private theorem centered (s : V → V → ℤ) :
    triples (fun i j k => s i j * s i k) = ∑ i, (∑ j, s i j) ^ 2 := by
  unfold triples
  apply Finset.sum_congr rfl
  intro i _
  rw [pow_two, Finset.sum_mul]
  exact Finset.sum_congr rfl (fun j _ => (Finset.mul_sum ..).symm)

omit [DecidableEq V] in
private theorem centered_second (s : V → V → ℤ) :
    triples (fun i j k => s j i * s j k) = ∑ i, (∑ j, s i j) ^ 2 := by
  rw [← centered]
  exact Finset.sum_comm

omit [DecidableEq V] in
private theorem centered_third (s : V → V → ℤ) :
    triples (fun i j k => s k i * s k j) = ∑ i, (∑ j, s i j) ^ 2 := by
  rw [← centered_second]
  unfold triples
  exact Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)

/-- Exact signed-degree form of Goodman's identity for ordered triples.
All three degrees in a repeated-index term are accounted for by the diagonal corrections. -/
theorem triangle_identity (G : SimpleGraph V) [DecidableRel G.Adj] :
    4 * triples (triangle G) + 6 * (Fintype.card V : ℤ) ^ 2 =
    (Fintype.card V : ℤ) ^ 3 + 5 * Fintype.card V +
      3 * ∑ i : V, (∑ j : V, edgeSign G i j) ^ 2 := by
  have eqn := congrArg (triples (V := V)) (funext (fun i => funext (fun j =>
    funext (fun k => triangle_cell G i j k))))
  simp only [triples_add, triples_mul, centered, centered_second, centered_third] at eqn
  have da : triples (fun i j (_ : V) => delta i j) = (Fintype.card V : ℤ) ^ 2 := by
    simp [triples, ← Finset.mul_sum, sum_delta, pow_two]
  have db : triples (fun i (_ : V) k => delta i k) = (Fintype.card V : ℤ) ^ 2 := by
    simp [triples, sum_delta, pow_two]
  have dc : triples (fun (_ : V) j k => delta j k) = (Fintype.card V : ℤ) ^ 2 := by
    simp [triples, sum_delta, pow_two]
  have de : triples (fun i j k : V => delta i j * delta j k) = (Fintype.card V : ℤ) := by
    simp [triples, ← Finset.mul_sum, sum_delta]
  have ones : triples (fun _ _ _ : V => (1 : ℤ)) = (Fintype.card V : ℤ) ^ 3 := by
    simp [triples, pow_succ, mul_assoc]
  rw [da, db, dc, de, ones] at eqn
  linarith only [eqn]

theorem pair_cap (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ}
    (hk : 2 ≤ k) (hG : G.CliqueFree k) (hC : Gᶜ.CliqueFree k) {i j : V} (hij : G.Adj i j) :
    (commonFinset G {i, j}).card ≤ SimpleGraph.classicalRamsey (k - 2) k - 1 := by
  apply clique_common_bound G hk hG hC
  apply (mem_cliquesIn G _ _ _).2
  refine ⟨Finset.subset_univ _, ?_, ?_⟩
  · simpa only [Finset.coe_insert, Finset.coe_singleton, SimpleGraph.isClique_pair] using
      (fun _ : i ≠ j => hij)
  · simp [hij.ne]

/-- Summing completion caps over distinct ordered edges bounds all ordered monochromatic triangles. -/
theorem triangle_upper (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ} (hk : 2 ≤ k)
    (hG : G.CliqueFree k) (hC : Gᶜ.CliqueFree k) :
    triples (triangle G) ≤ (Fintype.card V : ℤ) * ((Fintype.card V : ℤ) - 1) *
      ((SimpleGraph.classicalRamsey (k - 2) k - 1 : ℕ) : ℤ) := by
  let b : ℤ := ((SimpleGraph.classicalRamsey (k - 2) k - 1 : ℕ) : ℤ)
  have cap (i j : V) : (∑ w : V, triangle G i j w) ≤ b * (1 - delta i j) := by
    have cnt : (∑ w : V, triangle G i j w) = ((completions G i j).card : ℤ) := by
      simp [triangle]
    rw [cnt]
    by_cases e : i = j
    · subst j
      simp [completions, delta]
    · simp only [delta, if_neg e, sub_zero, mul_one]
      by_cases h : G.Adj i j
      · rw [completions, if_pos h]
        dsimp only [b]
        exact_mod_cast pair_cap G hk hG hC h
      · have hc : Gᶜ.Adj i j := ⟨e, h⟩
        rw [completions, if_neg h, if_pos hc]
        dsimp only [b]
        exact_mod_cast pair_cap Gᶜ hk hC (by simpa using hG) hc
  calc
    _ ≤ ∑ i : V, ∑ j : V, b * (1 - delta i j) :=
      Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => cap i j))
    _ = _ := by
      simp [← Finset.mul_sum, Finset.sum_sub_distrib, sum_delta, b]
      <;> ring

/-- A two-edge scale bound for an actual Ramsey avoider of order at least two. -/
theorem avoider_order_le (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ} (hk : 3 ≤ k)
    (hN : 2 ≤ Fintype.card V) (hG : G.CliqueFree k) (hC : Gᶜ.CliqueFree k) :
    Fintype.card V ≤ 4 * SimpleGraph.classicalRamsey (k - 2) k + 1 := by
  let N : ℤ := Fintype.card V
  let R := SimpleGraph.classicalRamsey (k - 2) k
  have hR : 0 < R := by
    rcases classicalRamsey_attained (k - 2) k (⊥ : SimpleGraph (Fin R)) with q | q
    all_goals
      have hc := Fintype.card_le_of_injective q.some.toEmbedding q.some.toEmbedding.injective
      simp only [Fintype.card_fin] at hc
      omega
  have hcast : ((R - 1 : ℕ) : ℤ) = (R : ℤ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ R), Nat.cast_one]
  have hu := triangle_upper G (by omega : 2 ≤ k) hG hC
  change triples (triangle G) ≤ N * (N - 1) * ((R - 1 : ℕ) : ℤ) at hu
  rw [hcast] at hu
  have he := triangle_identity G
  change 4 * triples (triangle G) + 6 * N ^ 2 =
    N ^ 3 + 5 * N + 3 * ∑ i : V, (∑ j : V, edgeSign G i j) ^ 2 at he
  have hs : 0 ≤ ∑ i : V, (∑ j : V, edgeSign G i j) ^ 2 :=
    Finset.sum_nonneg (fun i _ => sq_nonneg _)
  have hN' : 2 ≤ N := by
    dsimp only [N]
    exact_mod_cast hN
  have p : 0 < N * (N - 1) := mul_pos (by omega) (by omega)
  have hfinal : N ≤ 4 * (R : ℤ) + 1 := by
    apply le_of_not_gt
    intro hn
    have hp := mul_pos p (sub_pos.mpr hn)
    nlinarith only [hu, he, hs, hp]
  dsimp only [N, R] at hfinal
  exact_mod_cast hfinal

/-- Consequence at the exact critical order. -/
theorem diagonalRamsey_le_four_offdiag_add_two (k : ℕ) (hk : 3 ≤ k) :
    SimpleGraph.diagonalRamsey k ≤ 4 * SimpleGraph.classicalRamsey (k - 2) k + 2 := by
  classical
  obtain ⟨G, hG, hC⟩ := exists_critical_graph (show 0 < k by omega)
  have hR := le_diagonalRamsey k
  have hn : 2 ≤ Fintype.card (Fin (SimpleGraph.diagonalRamsey k - 1)) := by
    rw [Fintype.card_fin]
    omega
  have h := avoider_order_le G hk hn hG hC
  rw [Fintype.card_fin] at h
  omega

end Erdos77Conference

#print axioms Erdos77Conference.triangle_identity
#print axioms Erdos77Conference.triangle_upper
#print axioms Erdos77Conference.avoider_order_le
#print axioms Erdos77Conference.diagonalRamsey_le_four_offdiag_add_two
