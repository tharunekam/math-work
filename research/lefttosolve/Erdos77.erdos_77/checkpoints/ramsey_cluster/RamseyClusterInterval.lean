import ClusterInterval
import RamseyDrift

open Filter Erdos77RamseyDrift
open scoped Topology

namespace Erdos77Cluster

/-- For the actual diagonal Ramsey sequence, every value between the lower
and upper subsequential logarithmic rates is a cluster value. -/
theorem ramseyLog_clusterSet_eq_Icc :
    {x : ℝ | MapClusterPt x atTop normalizedLog} =
      Set.Icc (liminf normalizedLog atTop) (limsup normalizedLog atTop) :=
  clusterSet_eq_Icc normalizedLog ⟨0, normalizedLog_nonneg⟩
    ⟨Real.log 4, normalizedLog_le_log_four⟩ eventually_small_log_drop

/-- Exact cluster set of the exponential rates asked for in Erdős 77. -/
theorem ramseyRoot_clusterSet_eq_Icc :
    {x : ℝ | MapClusterPt x atTop
      (fun k : ℕ => (SimpleGraph.diagonalRamsey k : ℝ) ^ (1 / (k : ℝ)))} =
        Set.Icc (liminf normalizedRoot atTop) (limsup normalizedRoot atTop) :=
  clusterSet_eq_Icc normalizedRoot ⟨1, fun n => (normalizedRoot_mem_Icc n).1⟩
    ⟨4, fun n => (normalizedRoot_mem_Icc n).2⟩ eventually_small_root_drop

/-- Each value in the actual root interval is realized by a strictly increasing
subsequence of clique sizes in the canonical diagonal Ramsey numbers. -/
theorem ramseyRoot_exists_subseq {t : ℝ}
    (ht : t ∈ Set.Icc (liminf normalizedRoot atTop) (limsup normalizedRoot atTop)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto
      (fun n => (SimpleGraph.diagonalRamsey (φ n) : ℝ) ^ (1 / (φ n : ℝ)))
      atTop (𝓝 t) :=
  exists_subseq_of_mem_Icc normalizedRoot ⟨1, fun n => (normalizedRoot_mem_Icc n).1⟩
    ⟨4, fun n => (normalizedRoot_mem_Icc n).2⟩ eventually_small_root_drop ht

#print axioms ramseyLog_clusterSet_eq_Icc
#print axioms ramseyRoot_clusterSet_eq_Icc
#print axioms ramseyRoot_exists_subseq

end Erdos77Cluster
