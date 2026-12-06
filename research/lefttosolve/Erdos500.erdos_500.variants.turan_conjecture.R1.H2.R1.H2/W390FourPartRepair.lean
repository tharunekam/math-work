import W390FourPart

/-! A single base-face change attains the four-part repair cost. -/

namespace W390FourPart

open W390Clone W390WeightedBlowup W390WeightedTransversals W390Representatives

/-- Change the unique triple omitting the designated base vertex. -/
def toggle (G : Finset (Finset (Fin 4))) (i : Fin 4) : Finset (Finset (Fin 4)) :=
  if face i ∈ G then G.erase (face i) else insert (face i) G

private theorem uniform_toggle (G : Finset (Finset (Fin 4)))
    (hG : G ⊆ Finset.univ.powersetCard 3) (i : Fin 4) :
    toggle G i ⊆ Finset.univ.powersetCard 3 := by
  have ht : face i ∈ (Finset.univ : Finset (Fin 4)).powersetCard 3 :=
    Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, face_card i⟩
  by_cases h : face i ∈ G
  · simpa only [toggle, if_pos h] using (Finset.erase_subset (face i) G).trans hG
  · simpa only [toggle, if_neg h] using Finset.insert_subset ht hG

/-- Independent of the weights, toggling any face repairs a one-edge or four-edge base. -/
theorem toggle_clean (G : Finset (Finset (Fin 4))) (bad : G.card = 1 ∨ G.card = 4)
    (i : Fin 4) : CleanOn (toggle G i) Finset.univ := by
  apply (clean_iff_card _).mpr
  by_cases h : face i ∈ G
  · rw [toggle, if_pos h, Finset.card_erase_of_mem h]
    omega
  · rw [toggle, if_neg h, Finset.card_insert_of_notMem h]
    omega

/-- The base edit family is the singleton consisting of the selected face. -/
theorem edits_toggle (G : Finset (Finset (Fin 4))) (i : Fin 4) :
    edits G (toggle G i) = {face i} := by
  ext e
  by_cases sel : face i ∈ G <;> by_cases same : e = face i <;>
    simp_all [edits, toggle]

/-- The blowup of the toggle is a clean repair of its exact product cost. -/
theorem toggle_attained {V : Type*} [Fintype V] [DecidableEq V] (c : V → Fin 4)
    (hpos : ∀ i, 0 < Fintype.card (Fiber c i)) (G : Finset (Finset (Fin 4)))
    (hG : G ⊆ Finset.univ.powersetCard 3) (bad : G.card = 1 ∨ G.card = 4) (i : Fin 4) :
    CleanOn (pull c (toggle G i)) Finset.univ ∧
      (edits (pull c G) (pull c (toggle G i))).card = weight c (face i) := by
  obtain ⟨hc, he⟩ := clean_repair_attained c hpos G (toggle G i) hG
    (uniform_toggle G hG i) (toggle_clean G bad i)
  exact ⟨hc, he.trans (by simp only [weightedCost, edits_toggle, Finset.sum_singleton])⟩

/-- A repair attaining the optimum in the registered unordered edit metric.
For a bad base its cost is the product of the three smaller class sizes. -/
theorem exact_repair_cost {V : Type*} [Fintype V] [DecidableEq V] (c : V → Fin 4)
    (hpos : ∀ i, 0 < Fintype.card (Fiber c i)) (m : Fin 4)
    (largest : ∀ i, Fintype.card (Fiber c i) ≤ Fintype.card (Fiber c m))
    (A : Finset (Finset (Fin 4))) (hA : A ⊆ Finset.univ.powersetCard 3) :
    let d := if A.card = 1 ∨ A.card = 4 then weight c (face m) else 0
    ∃ B : Finset (Finset V), B ⊆ Finset.univ.powersetCard 3 ∧ CleanOn B Finset.univ ∧
      W390.editCost (pull c A) B = d ∧
      ∀ H : Finset (Finset V), H ⊆ Finset.univ.powersetCard 3 → CleanOn H Finset.univ →
        d ≤ W390.editCost (pull c A) H := by
  dsimp only
  by_cases bad : A.card = 1 ∨ A.card = 4
  · rw [if_pos bad]
    obtain ⟨clean, cost⟩ := toggle_attained c hpos A hA bad m
    refine ⟨pull c (toggle A m), pull_uniform _ _, clean,
      (edits_card _ _).symm.trans cost, ?_⟩
    intro H hH hc
    exact lower c hpos m largest A H hA hH bad hc
  · rw [if_neg bad]
    have clean := (clean_iff_card A).mpr
      ⟨fun h => bad (Or.inl h), fun h => bad (Or.inr h)⟩
    exact ⟨pull c A, pull_uniform _ _,
      pull_clean c A hA Finset.univ (fun _ => Finset.mem_univ _) clean,
      by simp [W390.editCost], fun _ _ _ => Nat.zero_le _⟩

/-- An unused color leaves only three base vertices in the range. Every such
pullback is already clean, for each of the sixteen uniform base graphs. -/
theorem clean_of_missing_class {V : Type*} [Fintype V] [DecidableEq V] (c : V → Fin 4)
    (i : Fin 4) (missing : ∀ x, c x ≠ i) (A : Finset (Finset (Fin 4)))
    (hA : A ⊆ Finset.univ.powersetCard 3) : CleanOn (pull c A) Finset.univ := by
  apply pull_clean c A hA (face i)
  · intro x
    exact Finset.mem_erase.mpr ⟨missing x, Finset.mem_univ _⟩
  · intro S hsub hs
    have h := Finset.card_le_card hsub
    rw [face_card, hs] at h
    omega

end W390FourPart
