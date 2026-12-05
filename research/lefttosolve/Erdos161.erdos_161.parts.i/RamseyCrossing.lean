import PartTwo
import FormalConjecturesForMathlib.Combinatorics.Ramsey
import Endpoint
import InverseGrowth

/-! The canonical diagonal triple Ramsey number controls the zero-density threshold in Erdős problem 161. -/

namespace Erdos161Endpoint

/-- A clique guaranteed for every colouring on `m` vertices remains guaranteed
on any larger vertex set, by restriction to the first `m` vertices. -/
theorem ramseyOn_of_le {m n t k : ℕ} (hmn : m ≤ n) (hm : RamseyOn m t k) :
    RamseyOn n t k := by
  classical
  intro col
  let f := Fin.castLEEmb hmn
  obtain ⟨S, hS, b, hmono⟩ := hm (fun e => col (e.map f))
  refine ⟨S.map f, by simpa using hS, b, ?_⟩
  intro e he
  obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp he
  obtain ⟨u, hu, rfl⟩ := Finset.subset_map_iff.mp hsub
  exact hmono u (Finset.mem_powersetCard.mpr ⟨hu, by simpa using hcard⟩)

private theorem forcing_sizes_nonempty (t k : ℕ) :
    ({n : ℕ | RamseyOn n t k} : Set ℕ).Nonempty := by
  obtain ⟨n, _, h⟩ := Mubayi.Ramsey.finite_hypergraph_ramsey t k
  refine ⟨n, fun col => ?_⟩
  obtain ⟨S, hS, b, hb⟩ := h col
  refine ⟨S, hS, b, fun e he => ?_⟩
  obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp he
  exact hb e hsub hcard

/-- Convert the catalogue's subset/cardinality presentation to the powersetCard
presentation of the same family of monochromatic sets. -/
private theorem ramsey_eq_sInf (t k : ℕ) :
    Combinatorics.hypergraphRamsey t k = sInf {n : ℕ | RamseyOn n t k} := by
  simp only [Combinatorics.hypergraphRamsey, RamseyOn, Finset.mem_powersetCard, and_imp]

theorem hypergraphRamsey_le_iff (n t k : ℕ) :
    Combinatorics.hypergraphRamsey t k ≤ n ↔ RamseyOn n t k := by
  rw [ramsey_eq_sInf]
  constructor
  · intro hn
    exact ramseyOn_of_le hn (Nat.sInf_mem (forcing_sizes_nonempty t k))
  · exact fun h => Nat.sInf_le h

theorem zero_threshold_crossing (n t k : ℕ) :
    Hypergraph.balancedColoringThreshold n t 0 ≤ k ↔ n < Combinatorics.hypergraphRamsey t k := by
  calc
    _ ↔ ¬ k < Hypergraph.balancedColoringThreshold n t 0 := not_lt.symm
    _ ↔ ¬ RamseyOn n t k := not_congr (ramseyOn_iff_lt_threshold n t k).symm
    _ ↔ ¬ Combinatorics.hypergraphRamsey t k ≤ n := not_congr (hypergraphRamsey_le_iff n t k).symm
    _ ↔ _ := not_le

/-- The endpoint question at uniformity three reduces to an eventual
quadratic exponent upper bound for the diagonal two-colour Ramsey number. -/
theorem triples_ramsey_envelope_iff_endpoint_lower :
    (∃ C K : ℕ, ∀ k ≥ K, Combinatorics.hypergraphRamsey 3 k ≤ 2 ^ (C * (k + 1)) ^ 2) ↔
      ∃ D : ℕ, ∀ n : ℕ, 0 < n →
        Nat.sqrt (Nat.log 2 n) < D * (Hypergraph.balancedColoringThreshold n 3 0 + 1) :=
  Erdos161InverseGrowth.eventual_envelope_iff_sqrt_log
    (fun n k => zero_threshold_crossing n 3 k)

/-- Below an integral cutoff the square root of the binary logarithm has
exactly the same comparison in the natural and real number systems. -/
theorem sqrt_natLog_lt_iff_real {n B : ℕ} (hn : 0 < n) :
    Nat.sqrt (Nat.log 2 n) < B ↔ Real.sqrt (Real.logb 2 n) < (B : ℝ) := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hx : 0 ≤ Real.logb 2 n :=
    div_nonneg (Real.log_nonneg hn1) (Real.log_nonneg (by norm_num))
  calc
    _ ↔ Nat.log 2 n < B ^ 2 := Nat.sqrt_lt'
    _ ↔ n < 2 ^ (B ^ 2) := Nat.log_lt_iff_lt_pow (by decide) hn.ne'
    _ ↔ (n : ℝ) < (2 : ℝ) ^ (B ^ 2) := by norm_cast
    _ ↔ Real.logb 2 n < ((B ^ 2 : ℕ) : ℝ) := by
      rw [Real.logb_lt_iff_lt_rpow (by norm_num : (1 : ℝ) < 2) hn', Real.rpow_natCast]
    _ ↔ _ := by rw [Real.sqrt_lt hx (Nat.cast_nonneg B), Nat.cast_pow]

theorem triples_ramsey_envelope_iff_real_endpoint :
    (∃ C K : ℕ, ∀ k ≥ K, Combinatorics.hypergraphRamsey 3 k ≤ 2 ^ (C * (k + 1)) ^ 2) ↔
      ∃ D : ℕ, ∀ n : ℕ, 0 < n →
        Real.sqrt (Real.logb 2 n) < ((D * (Hypergraph.balancedColoringThreshold n 3 0 + 1) : ℕ) : ℝ) := by
  rw [triples_ramsey_envelope_iff_endpoint_lower]
  constructor
  · rintro ⟨D, h⟩
    exact ⟨D, fun n hn => (sqrt_natLog_lt_iff_real hn).mp (h n hn)⟩
  · rintro ⟨D, h⟩
    exact ⟨D, fun n hn => (sqrt_natLog_lt_iff_real hn).mpr (h n hn)⟩

end Erdos161Endpoint

#print axioms Erdos161Endpoint.zero_threshold_crossing
#print axioms Erdos161Endpoint.triples_ramsey_envelope_iff_endpoint_lower
#print axioms Erdos161Endpoint.triples_ramsey_envelope_iff_real_endpoint
