import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Sequences
import Mathlib.Tactic.Linarith

open Filter
open scoped Topology

namespace Erdos77Cluster

/-- A finite down-crossing of a real level contains a single adjacent crossing. -/
theorem exists_downcross {u : ℕ → ℝ} {t : ℝ} {i j : ℕ}
    (hij : i ≤ j) (hi : t ≤ u i) (hj : u j < t) :
    ∃ n, i ≤ n ∧ n < j ∧ t ≤ u n ∧ u (n + 1) < t := by
  induction j with
  | zero =>
      have heq : i = 0 := by omega
      exact (not_lt_of_ge hi (heq.symm ▸ hj)).elim
  | succ j ih =>
      have hij' : i ≤ j := by
        by_contra! h
        have heq : i = j + 1 := by omega
        exact (not_lt_of_ge hi) (heq.symm ▸ hj)
      by_cases hprev : u j < t
      · obtain ⟨n, hin, hnj, hn, hn'⟩ := ih hij' hprev
        exact ⟨n, hin, by omega, hn, hn'⟩
      · exact ⟨j, hij', Nat.lt_succ_self _, le_of_not_gt hprev, hj⟩

/-- Arbitrarily late visits above and below a level, together with vanishing
one-sided downward steps, force that level to be attained as a cluster value. -/
theorem mapClusterPt_of_downcross {u : ℕ → ℝ} {t : ℝ}
    (hbelow : ∃ᶠ n in atTop, u n < t) (habove : ∃ᶠ n in atTop, t < u n)
    (hdown : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, u n - u (n + 1) < ε) :
    MapClusterPt t atTop u := by
  apply mapClusterPt_iff_frequently.mpr
  intro s hs
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hs
  obtain ⟨M, hM⟩ := eventually_atTop.mp (hdown ε hε)
  apply frequently_atTop.mpr
  intro N
  obtain ⟨i, hi, hti⟩ := frequently_atTop.mp habove (max M N)
  obtain ⟨j, hij, hj⟩ := frequently_atTop.mp hbelow i
  obtain ⟨n, hin, _, hn, hn'⟩ := exists_downcross hij hti.le hj
  refine ⟨n + 1, by omega, hball ?_⟩
  rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (sub_neg.mpr hn')]
  have hslope := hM n (by omega)
  linarith

/-- The cluster values of a bounded real sequence form the full closed interval
between its lower and upper limits whenever only its downward steps vanish. -/
theorem clusterSet_eq_Icc (u : ℕ → ℝ)
    (hlo : ∃ a : ℝ, ∀ n, a ≤ u n) (hhi : ∃ b : ℝ, ∀ n, u n ≤ b)
    (hdown : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, u n - u (n + 1) < ε) :
    {x : ℝ | MapClusterPt x atTop u} = Set.Icc (liminf u atTop) (limsup u atTop) := by
  have hlo' : IsBoundedUnder (· ≥ ·) atTop u := isBoundedUnder_of hlo
  have hhi' : IsBoundedUnder (· ≤ ·) atTop u := isBoundedUnder_of hhi
  ext t
  change MapClusterPt t atTop u ↔ liminf u atTop ≤ t ∧ t ≤ limsup u atTop
  constructor
  · exact fun ht => ⟨ht.liminf_le hlo', ht.le_limsup hhi'⟩
  rintro ⟨hl, hh⟩
  rcases hl.eq_or_lt with rfl | hl
  · exact MapClusterPt.liminf (IsBounded.isCobounded_ge hhi') hlo'
  rcases hh.eq_or_lt with rfl | hh
  · exact MapClusterPt.limsup (IsBounded.isCobounded_le hlo') hhi'
  exact mapClusterPt_of_downcross
    (frequently_lt_of_liminf_lt (IsBounded.isCobounded_ge hhi') hl)
    (frequently_lt_of_lt_limsup (IsBounded.isCobounded_le hlo') hh) hdown

/-- Every point of the interval is the limit of a strictly increasing subsequence. -/
theorem exists_subseq_of_mem_Icc (u : ℕ → ℝ)
    (hlo : ∃ a : ℝ, ∀ n, a ≤ u n) (hhi : ∃ b : ℝ, ∀ n, u n ≤ b)
    (hdown : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, u n - u (n + 1) < ε)
    {t : ℝ} (ht : t ∈ Set.Icc (liminf u atTop) (limsup u atTop)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (u ∘ φ) atTop (𝓝 t) := by
  rw [← clusterSet_eq_Icc u hlo hhi hdown] at ht
  exact MapClusterPt.tendsto_subseq ht

#print axioms exists_downcross
#print axioms mapClusterPt_of_downcross
#print axioms clusterSet_eq_Icc
#print axioms exists_subseq_of_mem_Icc

end Erdos77Cluster
