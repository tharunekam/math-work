import CanonicalPairPadding
import VacancyPrice

/-! Exact edge count for independent layers and density contraction for
four identical old layers. -/

open SimpleGraph Finset
open scoped Classical BigOperators
open OMA.R_Erdos86_erdos_86_R2

namespace MathFleet.W58.CanonicalPairPadding

open MathFleet.W58.PairPadding (Rail)
open MathFleet.W58.VacancyPrice (excess)

theorem graph_edges {n : ℕ} (H : Rail → SimpleGraph (Cube n)) (color : Cube n → Bool) :
    (graph H color).edgeSet.ncard = (∑ y, (H y).edgeSet.ncard) + 2^(n+1) := by
  classical
  have hsum : (∑ v : Cube (n+2), (H (view v).2).degree (view v).1) =
      ∑ y : Rail, ∑ x : Cube n, (H y).degree x := by
    calc
      _ = ∑ p : Cube n × Rail, (H p.2).degree p.1 :=
        (rails n).sum_comp (fun p => (H p.2).degree p.1)
      _ = _ := by rw [Fintype.sum_prod_type, Finset.sum_comm]
  have ord : Fintype.card (Cube (n+2)) = 2^(n+2) := by simp [Fintype.card_pi]
  have hhand : 2 * (graph H color).edgeSet.ncard =
      (∑ y : Rail, ∑ x : Cube n, (H y).degree x) + 2^(n+2) := by
    calc
      _ = ∑ v : Cube (n+2), (graph H color).degree v :=
        (sum_degree_eq_twice_ncard (graph H color)).symm
      _ = _ := by
        simp only [graph_degree, sum_add_distrib, sum_const, card_univ, ord,
          nsmul_eq_mul, mul_one, hsum]
        simp
  have layers : (∑ y : Rail, ∑ x : Cube n, (H y).degree x) =
      2 * ∑ y : Rail, (H y).edgeSet.ncard := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun y _ => sum_degree_eq_twice_ncard (H y))
  have hp : (2 : ℕ)^(n+2) = 2*2^(n+1) := by
    rw [pow_succ, Nat.mul_comm]
  rw [layers, hp] at hhand
  omega

theorem graph_edges_repeat {n : ℕ} (H : SimpleGraph (Cube n)) (color : Cube n → Bool) :
    (graph (fun _ => H) color).edgeSet.ncard = 4*H.edgeSet.ncard + 2^(n+1) := by
  rw [graph_edges]
  simp [Rail]

theorem graph_excess_repeat {n : ℕ} (hn : 0 < n) (H : SimpleGraph (Cube n)) :
    excess (graph (fun _ => H) parity) = (n : ℝ)/((n : ℝ)+2) * excess H := by
  have hp : (2 : ℝ)^(n+1) = 4*2^(n-1) := by
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    change (2 : ℝ)^((m+1)+1) = 4*2^m
    rw [pow_succ, pow_succ]
    ring
  have hsub : n+2-1 = n+1 := by omega
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hd : (n : ℝ) + 2 ≠ 0 := by positivity
  have hw : (2 : ℝ)^(n-1) ≠ 0 := by positivity
  unfold excess
  rw [graph_edges_repeat, hsub]
  push_cast
  rw [hp]
  field_simp [hn'.ne', hd, hw]
  ring

end MathFleet.W58.CanonicalPairPadding

#print axioms MathFleet.W58.CanonicalPairPadding.graph_edges
#print axioms MathFleet.W58.CanonicalPairPadding.graph_excess_repeat
