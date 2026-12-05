import W390ThreeCharges
import W390AnchoredCharges
import W390BlowupCounts
import W390PrescribedClasses

/-! Optimal clean repairs for the nine-vertex quartic-obstruction family. -/

namespace W390AnchoredOptimum

open W390Representatives W390WeightedTransversals W390WeightedBlowup W390Clone
open W390AnchoredWitness W390AnchoredCharges W390ThreeCharges W390BlowupCounts

variable {V : Type*} [Fintype V]

theorem base_repair_cost (c : V → Vertex) (q M : ℕ)
    (sizes : ∀ i, Fintype.card (Fiber c i) = if i ∈ heavy then M else q) :
    weightedCost c witness repair = q^3 + q^2*M + q*M^2 := by
  have by_count (e : Finset Vertex) (h₃ : e.card = 3) (k : ℕ) (hk : (e ∩ heavy).card = k) :
      weight c e = M^k * q^(3-k) := by rw [triple_weight_by_count c heavy e q M sizes h₃, hk]
  have w₀ := by_count (triple 0 1 2) (by decide +kernel) 0 (by decide +kernel)
  have w₁ := by_count (triple 1 2 6) (by decide +kernel) 1 (by decide +kernel)
  have w₂ := by_count (triple 1 6 8) (by decide +kernel) 2 (by decide +kernel)
  have changes : edits witness repair = {triple 0 1 2, triple 1 2 6, triple 1 6 8} := repair_edits
  have hfirst : triple 0 1 2 ∉ ({triple 1 2 6, triple 1 6 8} : Graph) := by decide +kernel
  have hsecond : triple 1 2 6 ∉ ({triple 1 6 8} : Graph) := by decide +kernel
  rw [weightedCost, changes, Finset.sum_insert hfirst, Finset.sum_insert hsecond,
    Finset.sum_singleton, w₀, w₁, w₂]
  ring

variable [DecidableEq V]

/-- The exact optimum on all blowups with the prescribed sizes, even when
light and heavy sizes coincide. -/
theorem optimum (c : V → Vertex) (q M : ℕ) (hq : 0 < q) (hqM : q ≤ M)
    (sizes : ∀ i, Fintype.card (Fiber c i) = if i ∈ heavy then M else q) :
    (∀ G : Finset (Finset V), G ⊆ Finset.univ.powersetCard 3 → W390Structure.Clean G →
      q^3 + q^2*M + q*M^2 ≤ (edits (pull c witness) G).card) ∧
    W390Structure.Clean (pull c repair) ∧
      (edits (pull c witness) (pull c repair)).card = q^3 + q^2*M + q*M^2 := by
  have pos (i) : 0 < Fintype.card (Fiber c i) := by rw [sizes]; split <;> omega
  constructor
  · intro G hG hc
    apply W390ThreeCharges.lower c heavy q M hq hqM sizes witness witness_uniform _ G hG
      ((cleanOn_univ_iff G hG).mpr hc)
    intro B hB hclean
    have h := (cleanOn_univ_iff B hB).mp hclean
    exact ⟨zero_heavy_edit B hB h, one_heavy_edit B hB h, boundary_edit B hB h⟩
  · obtain ⟨clean, cost⟩ := clean_repair_attained c pos witness repair witness_uniform repair_uniform
      ((cleanOn_univ_iff repair repair_uniform).mpr repair_clean)
    exact ⟨(cleanOn_univ_iff _ (pull_uniform c repair)).mp clean,
      cost.trans (base_repair_cost c q M sizes)⟩

/-- Finite hosts of order 4q+5M with specified bad-four count and sharp
registered edit cost, including an attaining uniform clean repair. -/
theorem exists_exact_host (q M : ℕ) (hq : 0 < q) (hqM : q ≤ M) :
    ∃ G : Finset (Finset (Fin (4*q + 5*M))), G ⊆ Finset.univ.powersetCard 3 ∧
      ¬ G.ContainsCompleteHypergraph 3 4 ∧ (W390.singleFour G).card = q^4 ∧
      (∀ H : Finset (Finset (Fin (4*q + 5*M))), H ⊆ Finset.univ.powersetCard 3 →
        W390Structure.Clean H → q^3 + q^2*M + q*M^2 ≤ (G \ H).card + (H \ G).card) ∧
      ∃ H : Finset (Finset (Fin (4*q + 5*M))), H ⊆ Finset.univ.powersetCard 3 ∧
        W390Structure.Clean H ∧ (G \ H).card + (H \ G).card = q^3 + q^2*M + q*M^2 := by
  have h₅ : heavy.card = 5 := by decide +kernel
  have h₄ : exceptional.card = 4 := by decide +kernel
  have disj : Disjoint exceptional heavy := by decide +kernel
  obtain ⟨c, sizes⟩ := W390PrescribedClasses.two_size_coloring heavy q M (4*q + 5*M)
    (by norm_num [h₅, Vertex])
  have pos (i) : 0 < Fintype.card (Fiber c i) := by rw [sizes]; split <;> omega
  have pop : weight c exceptional = q^4 := by
    calc
      _ = ∏ _i ∈ exceptional, q := Finset.prod_congr rfl
        (fun i hi => (sizes i).trans (if_neg ((Finset.disjoint_left.mp disj) hi)))
      _ = _ := by simp [h₄]
  obtain ⟨lower, upper, cost⟩ := optimum c q M hq hqM sizes
  refine ⟨pull c witness, pull_uniform c witness, free_pull c witness witness_uniform witness_free,
    (unique_single_count c pos witness witness_uniform exceptional witness_singleFour).trans pop,
    ?_, pull c repair, pull_uniform c repair, upper, ?_⟩
  · intro H hH hc
    rw [← edits_card]
    exact lower H hH hc
  · rw [← edits_card]
    exact cost

end W390AnchoredOptimum
