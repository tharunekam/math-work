import W390SixVertexObstruction
import W390WeightedBlowup
import W390CleanFacts

/-! Exact optimal edit cost for unequal blowups of the six-vertex obstruction. -/

namespace W390WeightedWitness

open W390SixVertexObstruction W390Representatives W390WeightedTransversals
open W390WeightedBlowup W390Clone

private def inner : Graph := exceptional.powersetCard 3
private def outerFixed : Finset Graph := inner.powerset.image (fun t => (witness \ inner) ∪ t)

/-- Choose the forcing quartet for the first changed inner triple. -/
private def test (G : Graph) : Finset Vertex :=
  if triple 0 2 3 ∈ G then quartet 0 2 3 4 else
  if triple 0 2 5 ∈ G then quartet 0 1 2 5 else
  if triple 0 3 5 ∈ G then quartet 0 1 3 5 else
  if triple 2 3 5 ∉ G then quartet 2 3 4 5 else exceptional

private def rejected : Finset Graph := outerFixed.filter (fun G =>
  (test G).card = 4 ∧ ((G.hypergraphInduce (test G)).card = 1 ∨ (test G).powersetCard 3 ⊆ G))

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

private theorem rejects_sixteen : outerFixed ⊆ rejected := by decide +kernel

private theorem agree {G H : Graph} {e : Finset Vertex} (he : e ∉ edits G H) :
    e ∈ G ↔ e ∈ H := by
  simp only [edits, Finset.mem_union, Finset.mem_sdiff, not_or] at he
  tauto

private theorem induced_inner (G : Graph) (hG : G ⊆ Finset.univ.powersetCard 3) :
    G.hypergraphInduce exceptional = G ∩ inner := by
  ext e
  simp only [Finset.hypergraphInduce, Finset.mem_filter, Finset.mem_inter,
    inner, Finset.mem_powersetCard]
  exact ⟨fun h => ⟨h.1, h.2, (Finset.mem_powersetCard.mp (hG h.1)).2⟩,
    fun h => ⟨h.1, h.2.1⟩⟩

/-- A clean base repair changes both an inner and an outer triple. -/
theorem two_charges (H : Graph) (hH : H ⊆ Finset.univ.powersetCard 3) (hc : clean H) :
    (∃ e ∈ edits witness H, e ∈ exceptional.powersetCard 3) ∧
    (∃ f ∈ edits witness H, f ∉ exceptional.powersetCard 3) := by
  constructor
  · by_contra absent
    have unchanged : witness ∩ inner = H ∩ inner := by
      ext e
      by_cases hi : e ∈ inner
      · have he : e ∉ edits witness H := fun hd => absent ⟨e, hd, hi⟩
        simp only [Finset.mem_inter, agree he]
      · simp [hi]
    have hm : exceptional ∈ W390.singleFour witness := by
      rw [witness_singleFour]
      exact Finset.mem_singleton_self _
    obtain ⟨h₄, h₁⟩ := W390.mem_singleFour.mp hm
    rw [induced_inner witness witness_uniform, unchanged, ← induced_inner H hH] at h₁
    exact hc.2 exceptional h₄ h₁
  · by_contra absent
    have decomp : (witness \ inner) ∪ (H ∩ inner) = H := by
      ext e
      by_cases hi : e ∈ inner
      · simp [hi]
      · have he : e ∉ edits witness H := fun hd => absent ⟨e, hd, hi⟩
        simp [hi, agree he]
    have member : H ∈ outerFixed :=
      Finset.mem_image.mpr ⟨H ∩ inner, Finset.mem_powerset.mpr Finset.inter_subset_right, decomp⟩
    obtain ⟨_, h₄, match_bad⟩ := Finset.mem_filter.mp (rejects_sixteen member)
    rcases match_bad with h₁ | hfull
    · exact hc.2 (test H) h₄ h₁
    · exact hc.1 ⟨test H, h₄, hfull⟩

variable {V : Type*} [Fintype V]

private theorem inner_weight (c : V → Vertex) (q M : ℕ)
    (sizes : ∀ i, Fintype.card (Fiber c i) = if i ∈ exceptional then q else M)
    (e : Finset Vertex) (he : e ∈ exceptional.powersetCard 3) : weight c e = q^3 := by
  obtain ⟨sub, card⟩ := Finset.mem_powersetCard.mp he
  calc
    weight c e = ∏ _i ∈ e, q := by
      apply Finset.prod_congr rfl
      intro i hi
      rw [sizes, if_pos (sub hi)]
    _ = _ := by simp [card]

private theorem outer_weight (c : V → Vertex) (q M : ℕ) (hqM : q ≤ M)
    (sizes : ∀ i, Fintype.card (Fiber c i) = if i ∈ exceptional then q else M)
    (e : Finset Vertex) (h₃ : e.card = 3) (hout : e ∉ exceptional.powersetCard 3) :
    q^2 * M ≤ weight c e := by
  classical
  have exists_out : ∃ i ∈ e, i ∉ exceptional := by
    by_contra! h
    exact hout (Finset.mem_powersetCard.mpr ⟨h, h₃⟩)
  obtain ⟨i, hi, outside⟩ := exists_out
  have lower (s : Finset Vertex) : q^s.card ≤ ∏ j ∈ s, Fintype.card (Fiber c j) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert j s hj ih =>
      rw [Finset.card_insert_of_notMem hj, pow_succ, Finset.prod_insert hj]
      have hjq : q ≤ Fintype.card (Fiber c j) := by
        rw [sizes]
        split <;> omega
      exact (Nat.mul_le_mul ih hjq).trans_eq (mul_comm _ _)
  have two : (e.erase i).card = 2 := by rw [Finset.card_erase_of_mem hi, h₃]
  have hlo := lower (e.erase i)
  rw [two] at hlo
  have hbig : Fintype.card (Fiber c i) = M := by rw [sizes, if_neg outside]
  calc
    q^2 * M ≤ (∏ j ∈ e.erase i, Fintype.card (Fiber c j)) * M := Nat.mul_le_mul_right _ hlo
    _ = weight c e := by rw [← hbig]; exact e.prod_erase_mul _ hi

/-- Every clean weighted repair of the base costs at least q³ + q²M. -/
theorem weighted_lower (c : V → Vertex) (q M : ℕ) (hqM : q ≤ M)
    (sizes : ∀ i, Fintype.card (Fiber c i) = if i ∈ exceptional then q else M)
    (H : Graph) (hH : H ⊆ Finset.univ.powersetCard 3) (hc : clean H) :
    q^3 + q^2*M ≤ weightedCost c witness H := by
  obtain ⟨⟨e, he, hi⟩, ⟨f, hf, ho⟩⟩ := two_charges H hH hc
  have ef : e ≠ f := fun eq => ho (eq ▸ hi)
  have f₃ : f.card = 3 := by
    rcases Finset.mem_union.mp hf with h | h
    · exact (Finset.mem_powersetCard.mp (witness_uniform (Finset.mem_sdiff.mp h).1)).2
    · exact (Finset.mem_powersetCard.mp (hH (Finset.mem_sdiff.mp h).1)).2
  have included : ({e, f} : Graph) ⊆ edits witness H := by
    intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact he
    · exact hf
  calc
    q^3 + q^2*M ≤ weight c e + weight c f := by
      rw [inner_weight c q M sizes e hi]
      exact Nat.add_le_add_left (outer_weight c q M hqM sizes f f₃ ho) _
    _ = ∑ t ∈ ({e, f} : Graph), weight c t := by simp [ef]
    _ ≤ weightedCost c witness H := Finset.sum_le_sum_of_subset included

/-- The two deletions have weights q²M and q³, so the preceding bound is sharp. -/
theorem weighted_repair (c : V → Vertex) (q M : ℕ)
    (sizes : ∀ i, Fintype.card (Fiber c i) = if i ∈ exceptional then q else M) :
    weightedCost c witness repair = q^3 + q^2*M := by
  have changed : edits witness repair = {triple 2 3 4, triple 2 3 5} := by decide +kernel
  have ne : triple 2 3 4 ≠ triple 2 3 5 := by decide +kernel
  have light := inner_weight c q M sizes (triple 2 3 5) (by decide +kernel)
  have mixed : weight c (triple 2 3 4) = q^2*M := by
    unfold weight triple
    have h2 : (2 : Vertex) ∉ ({(3 : Vertex), (4 : Vertex)} : Finset Vertex) := by decide
    have h3 : (3 : Vertex) ∉ ({(4 : Vertex)} : Finset Vertex) := by decide
    rw [Finset.prod_insert h2, Finset.prod_insert h3, Finset.prod_singleton,
      sizes (2 : Vertex), sizes (3 : Vertex), sizes (4 : Vertex),
      if_pos (by decide : (2 : Vertex) ∈ exceptional),
      if_pos (by decide : (3 : Vertex) ∈ exceptional),
      if_neg (by decide : (4 : Vertex) ∉ exceptional)]
    ring
  simp only [weightedCost, changed, Finset.sum_insert (Finset.notMem_singleton.mpr ne),
    Finset.sum_singleton, mixed, light, Nat.add_comm]

variable [DecidableEq V]

/-- The exact optimal number of triple edits in every occupied unequal
six-class blowup, with the lower bound quantifying over all clean repairs. -/
theorem blowup_optimum (c : V → Vertex) (q M : ℕ) (hq : 0 < q) (hqM : q ≤ M)
    (sizes : ∀ i, Fintype.card (Fiber c i) = if i ∈ exceptional then q else M) :
    (∀ G : Finset (Finset V), G ⊆ Finset.univ.powersetCard 3 → CleanOn G Finset.univ →
      q^3 + q^2*M ≤ (edits (pull c witness) G).card) ∧
    CleanOn (pull c repair) Finset.univ ∧
      (edits (pull c witness) (pull c repair)).card = q^3 + q^2*M := by
  have pos (i) : 0 < Fintype.card (Fiber c i) := by rw [sizes]; split <;> omega
  constructor
  · intro G hG hc
    apply clean_repair_lower c pos witness G witness_uniform hG hc
    intro B hB cleanB
    exact weighted_lower c q M hqM sizes B hB ((cleanOn_univ_iff B hB).mp cleanB)
  · have best := clean_repair_attained c pos witness repair witness_uniform repair_uniform
      ((cleanOn_univ_iff repair repair_uniform).mpr repair_clean)
    exact ⟨best.1, best.2.trans (weighted_repair c q M sizes)⟩

end W390WeightedWitness
