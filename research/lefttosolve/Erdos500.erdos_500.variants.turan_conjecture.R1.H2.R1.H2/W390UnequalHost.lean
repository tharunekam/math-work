import W390WeightedBoundary
import W390UnequalWeights
import W390BlowupCounts
import W390PrescribedClasses
import W390ObstructionScale

/-! Nine-label hosts with the multiplicities that give the improved quartic coefficient. -/

namespace W390UnequalHost

open W390AnchoredWitness W390WeightedBoundary W390UnequalWeights W390Representatives
open W390WeightedTransversals W390WeightedBlowup W390BlowupCounts W390Clone

private theorem total_size (q M : ℕ) : ∑ i, classSize baseSize heavy q M i = 3416*q+1277*M := by
  have light_sum : (∑ i : Vertex, if i ∈ heavy then 0 else baseSize i) = 3416 := by decide +kernel
  have heavy_sum : (∑ i : Vertex, if i ∈ heavy then baseSize i else 0) = 1277 := by decide +kernel
  have separate (i : Vertex) : classSize baseSize heavy q M i =
      (if i ∈ heavy then 0 else baseSize i)*q + (if i ∈ heavy then baseSize i else 0)*M := by
    by_cases h : i ∈ heavy <;> simp [classSize, h]
  simp only [separate, Finset.sum_add_distrib, ← Finset.sum_mul, light_sum, heavy_sum]

private theorem edit_size (H : Graph) (hH : H ⊆ Finset.univ.powersetCard 3)
    {e : Finset Vertex} (he : e ∈ edits witness H) : e.card = 3 := by
  rcases Finset.mem_union.mp he with h | h
  · exact (Finset.mem_powersetCard.mp (witness_uniform (Finset.mem_sdiff.mp h).1)).2
  · exact (Finset.mem_powersetCard.mp (hH (Finset.mem_sdiff.mp h).1)).2

private theorem base_lower {V : Type*} [Fintype V] (c : V → Vertex) (q M : ℕ) (hscale : 19*q ≤ M)
    (sizes : ∀ i, Fintype.card (Fiber c i) = classSize baseSize heavy q M i)
    (H : Graph) (hH : H ⊆ Finset.univ.powersetCard 3) (clean : W390Structure.Clean H) :
    122974560*(q*M^2) ≤ weightedCost c witness H := by
  classical
  by_cases changed : ∃ e ∈ edits witness H, e ⊆ heavy
  · obtain ⟨e, he, sub⟩ := changed
    have card := edit_size H hH he
    have cap : e ∩ heavy = e := by ext i; exact ⟨fun h => (Finset.mem_inter.mp h).1,
      fun h => Finset.mem_inter.mpr ⟨h, sub h⟩⟩
    have parts := Finset.card_inter_add_card_sdiff e heavy
    rw [cap] at parts
    have zero : (e \ heavy).card = 0 := by omega
    have least : ∀ t ∈ heavy.powersetCard 3, 6740280 ≤ coefficient baseSize t := by decide +kernel
    have bound := least e (Finset.mem_powersetCard.mpr ⟨sub, card⟩)
    calc
      122974560*(q*M^2) ≤ (6740280*19)*(q*M^2) :=
        Nat.mul_le_mul_right _ (by decide)
      _ = 6740280*((19*q)*M^2) := by ring
      _ ≤ coefficient baseSize e * (M*M^2) :=
        Nat.mul_le_mul bound (Nat.mul_le_mul_right _ hscale)
      _ = weight c e := by rw [weight_eq c baseSize heavy e q M sizes, cap, card, zero]; ring
      _ ≤ weightedCost c witness H := Finset.single_le_sum (f := weight c) (fun _ _ => Nat.zero_le _) he
  · have fixed : HeavyFixed H := by
      intro e _ sub
      have absent : e ∉ edits witness H := fun he => changed ⟨e, he, sub⟩
      simp only [edits, Finset.mem_union, Finset.mem_sdiff] at absent
      constructor
      · intro memH
        by_contra missing
        exact absent (Or.inr ⟨memH, missing⟩)
      · intro memW
        by_contra missing
        exact absent (Or.inl ⟨memW, missing⟩)
    have sub : boundaryEdits H ⊆ edits witness H := Finset.filter_subset _ _
    calc
      122974560*(q*M^2) ≤ (∑ e ∈ boundaryEdits H, coefficient baseSize e)*(q*M^2) :=
        Nat.mul_le_mul_right _ (minimum_boundary_cost H hH clean fixed)
      _ = ∑ e ∈ boundaryEdits H, weight c e :=
        (sum_two_heavy c baseSize heavy (boundaryEdits H) q M sizes
          (fun _ he => edit_size H hH (sub he)) (fun _ he => (Finset.mem_filter.mp he).2)).symm
      _ ≤ weightedCost c witness H := Finset.sum_le_sum_of_subset sub

/-- Prescribed positive class sizes yield the exact number of exceptional four-sets. -/
theorem host_coloring (q M : ℕ) (hq : 0 < q) (hM : 0 < M) :
    ∃ c : Fin (3416*q+1277*M) → Vertex,
      (∀ i, Fintype.card (Fiber c i) = classSize baseSize heavy q M i) ∧
      (∀ i, 0 < Fintype.card (Fiber c i)) ∧
      (W390.singleFour (pull c witness)).card = 454757198760*q^4 := by
  obtain ⟨c, sizes⟩ := W390PrescribedClasses.exists_coloring _ _ (total_size q M)
  have base_pos : ∀ i : Vertex, 0 < baseSize i := by decide +kernel
  have scale_pos : ∀ i : Vertex, 0 < (if i ∈ heavy then M else q) := by
    intro i
    split <;> omega
  have pos (i) : 0 < Fintype.card (Fiber c i) := by
    rw [sizes]
    exact Nat.mul_pos (base_pos i) (scale_pos i)
  have exceptional_weight : weight c exceptional = 454757198760*q^4 := by
    have cap : (exceptional ∩ heavy).card = 0 := by decide +kernel
    have outside : (exceptional \ heavy).card = 4 := by decide +kernel
    have coeff : coefficient baseSize exceptional = 454757198760 := by decide +kernel
    rw [weight_eq c baseSize heavy exceptional q M sizes, cap, outside, coeff, pow_zero, one_mul]
  exact ⟨c, sizes, pos,
    (unique_single_count c pos witness witness_uniform exceptional witness_singleFour).trans exceptional_weight⟩

/-- The graph has exactly the displayed number of exceptional quartets. Every
uniform clean repair obeys the same weighted lower bound as its transversals. -/
theorem exists_host (q M : ℕ) (hq : 0 < q) (hscale : 19*q ≤ M) :
    ∃ G : Finset (Finset (Fin (3416*q+1277*M))), G ⊆ Finset.univ.powersetCard 3 ∧
      ¬ G.ContainsCompleteHypergraph 3 4 ∧ (W390.singleFour G).card = 454757198760*q^4 ∧
      ∀ H : Finset (Finset (Fin (3416*q+1277*M))), H ⊆ Finset.univ.powersetCard 3 →
        W390Structure.Clean H → 122974560*(q*M^2) ≤ (G \ H).card + (H \ G).card := by
  obtain ⟨c, sizes, pos, bad⟩ := host_coloring q M hq (by omega)
  refine ⟨pull c witness, pull_uniform c witness, free_pull c witness witness_uniform witness_free, bad, ?_⟩
  intro H hH clean
  rw [← edits_card]
  apply clean_repair_lower c pos witness H witness_uniform hH ((cleanOn_univ_iff H hH).mpr clean)
  intro B hB cleanB
  exact base_lower c q M hscale sizes B hB ((cleanOn_univ_iff B hB).mp cleanB)

/-- Multiplying every class size by k gives the same normalized obstruction
at arbitrarily large orders. -/
theorem scaled (q M : ℕ) (hq : 0 < q) (hscale : 19*q ≤ M) :
    W390ObstructionScale.ScaledWitness (3416*q+1277*M) (454757198760*q^4) (122974560*(q*M^2)) := by
  intro k hk
  have hm : 19*(k*q) ≤ k*M := by
    simpa only [Nat.mul_left_comm 19 k q] using Nat.mul_le_mul_left k hscale
  obtain ⟨G, uniform, free, bad, far⟩ := exists_host (k*q) (k*M) (Nat.mul_pos hk hq) hm
  refine ⟨3416*(k*q)+1277*(k*M), by ring, G, uniform, free, bad.trans (by ring), ?_⟩
  intro H hH clean
  calc
    k^3*(122974560*(q*M^2)) = 122974560*((k*q)*(k*M)^2) := by ring
    _ ≤ _ := far H hH clean

end W390UnequalHost
