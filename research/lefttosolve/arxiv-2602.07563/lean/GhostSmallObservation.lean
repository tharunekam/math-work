import GhostMatchingObservation

noncomputable section
open Set
open scoped BigOperators
namespace WastlundGhostSmallObservation

open WastlundGhostPhysical WastlundGhostDecodedRows WastlundGhostCloneCost
open WastlundGhostDeletion WastlundGhostSwitch WastlundGhostStatistic WastlundGhostEdge

variable {R C : Type*} [Fintype R] [Fintype C] [DecidableEq R] [DecidableEq C]

/-- The partial physical assignment on the deleted board takes values in its
actual surviving column set. -/
def survivingCols (k : ℕ) (S : Set C) (b : C) (p : Finset (Edge R C)) (hp : p ∈ small k S b) :
    p ↪ {c : C // c ≠ b} :=
  ⟨fun i => ⟨(cols p hp.1.1 i),hp.2 i.val i.property⟩,
    fun _ _ h => (cols p hp.1.1).injective (congrArg Subtype.val h)⟩

/-- Optimality of a legal support on the deleted physical board is equivalent
to comparing its cloned cost to all ordinary embeddings of the same size. -/
theorem cloneIff (k : ℕ) (S : Set C) (b : C) (p : Finset (Edge R C)) (hp : p ∈ small k S b)
    (w : R → C → ℝ) (x : C → ℝ) (B : ℝ) (hB : 0 ≤ B)
    (hw : ∀ r c,0 ≤ w r c) (hx : ∀ c,0 ≤ x c) (bound : amount w x p ≤ B) :
    best (small k S b) w x p ↔
      ∀ (r : p ↪ R ⊕ C) (c : p ↪ {j : C // j ≠ b}),
        (∑ i,cost w x S B (rows p hp.1.1 i) (survivingCols k S b p hp i).val) ≤
        ∑ i,cost w x S B (r i) (c i).val := by
  classical
  have pscore : (∑ i,cost w x S B (rows p hp.1.1 i) (survivingCols k S b p hp i).val) =
      amount w x p := scoreRows p hp.1.1 S hp.1.2.2 w x B
  constructor
  · intro h r c
    rw [pscore]
    let c' : p ↪ C := c.trans ⟨Subtype.val,Subtype.val_injective⟩
    by_cases hle : (∑ i,cost w x S B (r i) (c' i)) ≤ B
    · obtain ⟨hl,he,hprice⟩ := decodeBelow S r c' w x B hB hw hx hle
      have avoid (e) (hmem : e ∈ edges r c') : e.2 ≠ b := by
        obtain ⟨j,_,hj⟩ := Finset.mem_map.mp hmem
        have hc : c' j=e.2 := congrArg Prod.snd hj
        exact hc ▸ (c j).property
      have mem : edges r c' ∈ small k S b :=
        ⟨⟨hl,(edgesCard _ _).trans (by simpa using hp.1.2.1),he⟩,avoid⟩
      exact (h.2 _ mem).trans_eq hprice.symm
    · exact bound.trans (le_of_lt (lt_of_not_ge hle))
  · intro test
    refine ⟨hp,?_⟩
    intro t ht
    let E : (↥p) ≃ (↥t) := Fintype.equivOfCardEq (by simp only [Fintype.card_coe]; rw [hp.1.2.1,ht.1.2.1])
    have h := test (E.toEmbedding.trans (rows t ht.1.1)) (E.toEmbedding.trans (survivingCols k S b t ht))
    rw [pscore] at h
    exact h.trans_eq ((Equiv.sum_comp E (fun i : t => cost w x S B (rows t ht.1.1 i)
      (cols t ht.1.1 i))).trans (scoreRows t ht.1.1 S ht.1.2.2 w x B))

/-- The zero-rank deleted optimizer has empty physical support. -/
theorem emptyOptimal (b : C) (S : Set C) (w : R → C → ℝ) (x : C → ℝ)
    (p : Finset (Edge R C)) (hp : p ∈ small 0 S b) : best (small 0 S b) w x p := by
  refine ⟨hp,?_⟩
  intro t ht
  rw [Finset.card_eq_zero.mp hp.1.2.1,Finset.card_eq_zero.mp ht.1.2.1]

end WastlundGhostSmallObservation
