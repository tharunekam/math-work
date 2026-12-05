import CubeEmbedding

namespace Erdos132.Coverage
open Erdos132.PatternRestriction

/-- A retained representative of the same site cardinality. -/
def HasRepresentative {n : ℕ} (keep : ℕ → ℕ → Prop) (d : Colouring n 4) : Prop :=
  ∃ code, keep n code ∧ Nonempty (Embedding (packed n code) d)

/-- Transport a packed model across an equality of its site cardinality. -/
theorem reindex_site_count {m n k : Nat} {d : Colouring k 4} {code : Nat}
    (size : m = n) (e : Embedding (packed m code) d) : Nonempty (Embedding (packed n code) d) := by
  cases size
  exact ⟨e⟩

/-- Deleting the last site is the first operation of the coverage induction. -/
def deleteLast {n : ℕ} (d : Colouring (n+1) 4) : Colouring n 4 :=
  fun i j => d i.castSucc j.castSucc

private theorem label_deleteLast {n : ℕ} (d : Colouring (n+1) 4) (i j : Fin n) :
    label (deleteLast d) i j = label d i.castSucc j.castSucc := by
  by_cases h : i ≤ j
  · have h' : i.castSucc ≤ j.castSucc := h
    simp only [label,deleteLast,min_eq_left h,max_eq_right h,min_eq_left h',max_eq_right h']
  · have h' : j ≤ i := (lt_of_not_ge h).le
    have h'' : j.castSucc ≤ i.castSucc := h'
    simp only [label,deleteLast,min_eq_right h',max_eq_left h',min_eq_right h'',max_eq_left h'']

def deletionEmbedding {n : ℕ} (d : Colouring (n+1) 4) : Embedding (deleteLast d) d where
  site := ⟨Fin.castSucc, Fin.castSucc_injective n⟩
  colour := Function.Embedding.refl _
  edges i j _ := (label_deleteLast d i j).symm

private noncomputable def permOfFinEmbedding {n : ℕ} (e : Fin n ↪ Fin n) : Equiv.Perm (Fin n) :=
  Equiv.ofBijective e ⟨e.injective, Finite.surjective_of_injective e.injective⟩

/-- A single induction step. A realized old parent is relabelled, the new site's
row is classified, and its representative embeds back into the original graph. -/
theorem step {n : ℕ} {keep : ℕ → ℕ → Prop}
    (previous : ∀ c : Colouring n 4, Realizable c → HasRepresentative keep c)
    (rows : ∀ code, keep n code → ∀ r : Fin n → Fin 4,
      Realizable (addRow (packed n code) r) → HasRepresentative keep (addRow (packed n code) r))
    (d : Colouring (n+1) 4) (hd : Realizable d) : HasRepresentative keep d := by
  obtain ⟨p, keepP, ⟨parent⟩⟩ := previous (deleteLast d) (restrict_realization (deletionEmbedding d) hd)
  let v := permOfFinEmbedding parent.site
  let u := permOfFinEmbedding parent.colour
  have edges (i j : Fin n) (ne : i ≠ j) :
      label d (v i).castSucc (v j).castSucc = u (label (packed n p) i j) := by
    change label d (parent.site i).castSucc (parent.site j).castSucc = parent.colour (label (packed n p) i j)
    rw [← label_deleteLast]
    exact parent.edges i j ne
  obtain ⟨row, ⟨normalized⟩⟩ := extend_parent (packed n p) d v u edges
  obtain ⟨q, keepQ, ⟨found⟩⟩ := rows p keepP _ (restrict_realization normalized hd)
  exact ⟨q, keepQ, ⟨normalized.comp found⟩⟩

/-- A coverage theorem for every incident-edge assignment yields `step`'s row
classification after the algebraically forbidden entries have been eliminated. -/
theorem representatives_of_matches {n k : ℕ} {keep : ℕ → ℕ → Prop}
    (sites codes : Fin k → ℕ) (eligible : Fin k → Bool) (p : ℕ) (r : Fin n → Fin 4)
    (covers : Cubes.Match sites codes eligible p r)
    (split : ∀ j, eligible j = true → (¬ Realizable (packed (sites j) (codes j))) ∨
      sites j = n+1 ∧ keep (n+1) (codes j))
    (h : Realizable (addRow (packed n p) r)) : HasRepresentative keep (addRow (packed n p) r) := by
  obtain ⟨j, ok, w, checked⟩ := covers
  have e := Cubes.embeddingOfFull checked
  rcases split j ok with no | ⟨size, isKept⟩
  · exact (no (restrict_realization e h)).elim
  · refine ⟨codes j, isKept, ?_⟩
    exact reindex_site_count size e

end Erdos132.Coverage

#print axioms Erdos132.Coverage.step
#print axioms Erdos132.Coverage.representatives_of_matches
