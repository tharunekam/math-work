import W390PackingParameters
import W390TupleCover
import W390SingleFour

namespace W390Packing

abbrev PivotSlots (m q : ℕ) := Option (Fin m ⊕ Fin q)
abbrev PivotChoice (m q n : ℕ) := (_p : Fin n) × ((_r : Fin m → Fin n) × (Fin q → Fin n))

def assign {m q n : ℕ} (x : PivotChoice m q n) : PivotSlots m q → Fin n
  | none => x.1
  | some (.inl i) => x.2.1 i
  | some (.inr j) => x.2.2 j

theorem assign_injective {m q n : ℕ} : Function.Injective (@assign m q n) := by
  rintro ⟨p, r, c⟩ ⟨p', r', c'⟩ h
  have hp : p = p' := congrFun h none
  have hr : r = r' := funext fun i => congrFun h (some (.inl i))
  have hc : c = c' := funext fun j => congrFun h (some (.inr j))
  cases hp
  cases hr
  cases hc
  rfl

def columnSlots (m q : ℕ) : Fin q ↪ PivotSlots m q :=
  ⟨fun j => some (.inr j), fun _ _ h => Sum.inr.inj (Option.some.inj h)⟩

noncomputable def pivotWitnesses {n : ℕ} (G : Finset (Finset (Fin n))) (P : Finset (Fin n))
    (d m q : ℕ) : Finset (PivotChoice m q n) :=
  P.sigma (fun p => witnessPairs (pivotRows G p) d m q)

/-- Every joint witness contains four distinct slots displaying a forbidden four-set. -/
theorem witness_has_ordered_bad_four {n m q d : ℕ} (G : Finset (Finset (Fin n)))
    (hG : G ⊆ Finset.univ.powersetCard 3) (P : Finset (Fin n))
    (hsauer : (∑ i ∈ Finset.range 252, q.choose i) < m)
    {x : PivotChoice m q n} (hx : x ∈ pivotWitnesses G P d m q) :
    ∃ e : Fin 4 ↪ PivotSlots m q,
      Finset.univ.image (fun i => assign x (e i)) ∈ W390Clone.violations G := by
  classical
  have hxcol : x.2.2 ∈ separatingSamples (fun i => pivotRows G x.1 (x.2.1 i)) q :=
    (Finset.mem_sigma.mp (Finset.mem_sigma.mp hx).2).2
  obtain ⟨S, hS, hcover⟩ := bad_four_of_separating_slots G hG (assign x) none
    (fun i => some (.inl i)) (columnSlots m q) (Finset.mem_filter.mp hxcol).2 hsauer
  obtain ⟨e, he⟩ := ordered_four_lift (assign x) S ((W390Clone.mem_violations G S).mp hS).1 hcover
  exact ⟨e, he.symm ▸ hS⟩

/-- Compare all row/column witnesses over the bad pivots with all assignments
containing a forbidden four-set, keeping both multiplicities explicit. -/
theorem total_pivot_bound {n : ℕ} (G : Finset (Finset (Fin n)))
    (hG : G ⊆ Finset.univ.powersetCard 3) (P : Finset (Fin n)) (d m q L : ℕ)
    (hun : ∀ p ∈ P, ∀ C : Finset (Fin n), C.card < m →
      L ≤ (uncovered (pivotRows G p) d C).card)
    (hsauer : (∑ i ∈ Finset.range 252, q.choose i) < m)
    (hhalf : 2 * (m ^ 2 * (n - d) ^ q) ≤ n ^ q) :
    P.card * (L ^ m * n ^ q) ≤
      2 * ((W390Clone.violations G).card * (m + q + 1) ^ 4 * n ^ (m + q + 1 - 4)) := by
  classical
  have hlow : P.card * (L ^ m * n ^ q) ≤ 2 * (pivotWitnesses G P d m q).card := by
    calc
      _ = ∑ _p ∈ P, L ^ m * n ^ q := by simp
      _ ≤ ∑ p ∈ P, 2 * (witnessPairs (pivotRows G p) d m q).card :=
        Finset.sum_le_sum fun p hp => joint_half_density (pivotRows G p) d m q L (hun p hp) hhalf
      _ = _ := by simp [pivotWitnesses, Finset.mul_sum]
  let B := W390Clone.violations G
  let hits := B.biUnion (coveringMaps (PivotSlots m q))
  have hmap : (pivotWitnesses G P d m q).card ≤ hits.card := by
    apply Finset.card_le_card_of_injOn assign _ assign_injective.injOn
    intro x hx
    obtain ⟨e, he⟩ := witness_has_ordered_bad_four G hG P hsauer hx
    refine Finset.mem_biUnion.mpr ⟨_, he, Finset.mem_filter.mpr ⟨?_, ?_⟩⟩
    · letI : DecidableEq (PivotSlots m q) := fun a b => Classical.propDecidable (a = b)
      exact Finset.mem_univ _
    · intro v hv
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv
      exact Finset.mem_image_of_mem (assign x) (Finset.mem_univ (e i))
  have hslots : Fintype.card (PivotSlots m q) = m + q + 1 := by simp [PivotSlots]
  have hup : hits.card ≤ B.card * (m + q + 1) ^ 4 * n ^ (m + q + 1 - 4) := by
    simpa only [hslots, Fintype.card_fin] using
      four_set_union_bound (U := PivotSlots m q) B (fun S h => ((W390Clone.mem_violations G S).mp h).1)
  exact hlow.trans (Nat.mul_le_mul_left 2 (hmap.trans hup))

/-- On a tetrahedron-free uniform host the only forbidden four-sets are the one-edge sets. -/
theorem violations_eq_singleFour {n : ℕ} (G : Finset (Finset (Fin n)))
    (hG : G ⊆ Finset.univ.powersetCard 3) (hfree : ¬ G.ContainsCompleteHypergraph 3 4) :
    W390Clone.violations G = W390.singleFour G := by
  ext S
  rw [W390Clone.mem_violations, W390.mem_singleFour]
  constructor
  · rintro ⟨hs, h1 | h4⟩
    · exact ⟨hs, h1⟩
    · exfalso
      apply hfree
      refine ⟨S, hs, ?_⟩
      have hsub : G.hypergraphInduce S ⊆ S.powersetCard 3 := by
        intro e he
        obtain ⟨hg, hS⟩ := Finset.mem_filter.mp he
        exact Finset.mem_powersetCard.mpr ⟨hS, (Finset.mem_powersetCard.mp (hG hg)).2⟩
      have heq : G.hypergraphInduce S = S.powersetCard 3 := by
        apply Finset.eq_of_subset_of_card_le hsub
        simpa only [Finset.card_powersetCard, hs, h4] using (show (4 : ℕ).choose 3 ≤ 4 by decide)
      intro e he
      exact (Finset.mem_filter.mp (heq.symm ▸ he : e ∈ G.hypergraphInduce S)).1
  · exact fun h => ⟨h.1, Or.inl h.2⟩

end W390Packing
