import W390PivotCount
import W390SharpPackingBridge

namespace W390Packing

/-- Four-column shattering already forces an ordered forbidden four-set in
every separating row/column witness. Host assignments may repeat vertices. -/
theorem witness_has_ordered_bad_four_sharp {n m q d : ℕ}
    (G : Finset (Finset (Fin n))) (hG : G ⊆ Finset.univ.powersetCard 3)
    (P : Finset (Fin n))
    (hsauer : (∑ i ∈ Finset.range 4, q.choose i) < m)
    {x : PivotChoice m q n} (hx : x ∈ pivotWitnesses G P d m q) :
    ∃ e : Fin 4 ↪ PivotSlots m q,
      Finset.univ.image (fun i => assign x (e i)) ∈ W390Clone.violations G := by
  classical
  have hxcol : x.2.2 ∈ separatingSamples (fun i => pivotRows G x.1 (x.2.1 i)) q :=
    (Finset.mem_sigma.mp (Finset.mem_sigma.mp hx).2).2
  obtain ⟨S, hS, hcover⟩ := bad_four_of_separating_slots_four G hG (assign x) none
    (fun i => some (.inl i)) (columnSlots m q) (Finset.mem_filter.mp hxcol).2 hsauer
  obtain ⟨e, he⟩ := ordered_four_lift (assign x) S
    ((W390Clone.mem_violations G S).mp hS).1 hcover
  exact ⟨e, he.symm ▸ hS⟩

/-- The pivot counting argument only needs an ordered forbidden four-set in
each witness. This interface separates the counting from the shattering bound. -/
theorem total_pivot_bound_of_ordered_bad_four {n : ℕ}
    (G : Finset (Finset (Fin n))) (P : Finset (Fin n)) (d m q L : ℕ)
    (hun : ∀ p ∈ P, ∀ C : Finset (Fin n), C.card < m →
      L ≤ (uncovered (pivotRows G p) d C).card)
    (hhalf : 2 * (m ^ 2 * (n - d) ^ q) ≤ n ^ q)
    (hbad : ∀ x ∈ pivotWitnesses G P d m q, ∃ e : Fin 4 ↪ PivotSlots m q,
      Finset.univ.image (fun i => assign x (e i)) ∈ W390Clone.violations G) :
    P.card * (L ^ m * n ^ q) ≤
      2 * ((W390Clone.violations G).card * (m + q + 1) ^ 4 *
        n ^ (m + q + 1 - 4)) := by
  classical
  have hlow : P.card * (L ^ m * n ^ q) ≤ 2 * (pivotWitnesses G P d m q).card := by
    calc
      _ = ∑ _p ∈ P, L ^ m * n ^ q := by simp
      _ ≤ ∑ p ∈ P, 2 * (witnessPairs (pivotRows G p) d m q).card :=
        Finset.sum_le_sum fun p hp =>
          joint_half_density (pivotRows G p) d m q L (hun p hp) hhalf
      _ = _ := by simp [pivotWitnesses, Finset.mul_sum]
  let B := W390Clone.violations G
  let hits := B.biUnion (coveringMaps (PivotSlots m q))
  have hmap : (pivotWitnesses G P d m q).card ≤ hits.card := by
    apply Finset.card_le_card_of_injOn assign _ assign_injective.injOn
    intro x hx
    obtain ⟨e, he⟩ := hbad x hx
    refine Finset.mem_biUnion.mpr ⟨_, he, Finset.mem_filter.mpr ⟨?_, ?_⟩⟩
    · letI : DecidableEq (PivotSlots m q) := fun a b => Classical.propDecidable (a = b)
      exact Finset.mem_univ _
    · intro v hv
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv
      exact Finset.mem_image_of_mem (assign x) (Finset.mem_univ (e i))
  have hslots : Fintype.card (PivotSlots m q) = m + q + 1 := by simp [PivotSlots]
  have hup : hits.card ≤ B.card * (m + q + 1) ^ 4 * n ^ (m + q + 1 - 4) := by
    simpa only [hslots, Fintype.card_fin] using
      four_set_union_bound (U := PivotSlots m q) B
        (fun S h => ((W390Clone.mem_violations G S).mp h).1)
  exact hlow.trans (Nat.mul_le_mul_left 2 (hmap.trans hup))

/-- The original pivot-counting conclusion with the sharp four-column
Sauer threshold in place of the earlier larger threshold. -/
theorem total_pivot_bound_sharp {n : ℕ} (G : Finset (Finset (Fin n)))
    (hG : G ⊆ Finset.univ.powersetCard 3) (P : Finset (Fin n)) (d m q L : ℕ)
    (hun : ∀ p ∈ P, ∀ C : Finset (Fin n), C.card < m →
      L ≤ (uncovered (pivotRows G p) d C).card)
    (hsauer : (∑ i ∈ Finset.range 4, q.choose i) < m)
    (hhalf : 2 * (m ^ 2 * (n - d) ^ q) ≤ n ^ q) :
    P.card * (L ^ m * n ^ q) ≤
      2 * ((W390Clone.violations G).card * (m + q + 1) ^ 4 *
        n ^ (m + q + 1 - 4)) := by
  exact total_pivot_bound_of_ordered_bad_four G P d m q L hun hhalf
    (fun _ hx => witness_has_ordered_bad_four_sharp G hG P hsauer hx)

/-- The sharp integer row count supplies the strict Sauer threshold without
an additional hypothesis. For q ≥ 2 it is at most q cubed. -/
theorem total_pivot_bound_cubic {n : ℕ} (G : Finset (Finset (Fin n)))
    (hG : G ⊆ Finset.univ.powersetCard 3) (P : Finset (Fin n)) (d q L : ℕ)
    (hun : ∀ p ∈ P, ∀ C : Finset (Fin n), C.card < W390CubicSauer.rowCount q →
      L ≤ (uncovered (pivotRows G p) d C).card)
    (hhalf : 2 * (W390CubicSauer.rowCount q ^ 2 * (n - d) ^ q) ≤ n ^ q) :
    P.card * (L ^ W390CubicSauer.rowCount q * n ^ q) ≤
      2 * ((W390Clone.violations G).card * (W390CubicSauer.rowCount q + q + 1) ^ 4 *
        n ^ (W390CubicSauer.rowCount q + q + 1 - 4)) := by
  exact total_pivot_bound_sharp G hG P d (W390CubicSauer.rowCount q) q L
    hun (W390CubicSauer.sum_lt_rowCount q) hhalf

end W390Packing
