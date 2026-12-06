import HereditaryDecision
import PatternRestriction

namespace Erdos132.HereditaryColour

open Erdos132.PatternRestriction

theorem fullEdge_comm {n k : Nat} (g : Graph n k) (r : Row k) (i j : Fin (n+1)) :
    fullEdge g r i j = fullEdge g r j i := by
  by_cases eq : i = j
  · subst j
    rfl
  have different : i.val ≠ j.val := fun h => eq (Fin.ext h)
  by_cases hi : i.val < n <;> by_cases hj : j.val < n
  · by_cases ij : i.val ≤ j.val
    · have ji : ¬ j.val ≤ i.val := by omega
      simp [fullEdge,old,hi,hj,ij,ji]
    · have ji : j.val ≤ i.val := by omega
      simp [fullEdge,old,hi,hj,ij,ji]
  · simp [fullEdge,hi,hj]
  · simp [fullEdge,hi,hj]
  · have bi := i.isLt
    have bj := j.isLt
    omega

private theorem label_of_symm {n k : Nat} (g : Graph n k)
    (symm : ∀ a b, g a b = g b a) (i j : Fin n) :
    label g i j = g i j := by
  rcases le_total i j with ij | ji
  · simp [label,min_eq_left ij,max_eq_right ij]
  · simpa [label,min_eq_right ji,max_eq_left ji] using symm j i

def inducedEmbedding {m a n k : Nat} {small : Graph m a} {large : Graph n k}
    {v : Fin m → Fin n} {c : Fin a → Fin k}
    (symm : ∀ i j, large i j = large j i) (h : Valid small large v c) :
    Embedding small large where
  site := ⟨v,h.1⟩
  colour := ⟨c,h.2.1⟩
  edges := by
    intro i j ne
    change label large (v i) (v j) = c (label small i j)
    rw [label_of_symm large symm]
    rcases lt_or_gt_of_ne ne with ij | ji
    · simpa [label,min_eq_left ij.le,max_eq_right ij.le] using h.2.2 i j ij
    · rw [symm (v i) (v j)]
      simpa [label,min_eq_right ji.le,max_eq_left ji.le] using h.2.2 j i ji

/-- A checked complete decision tree for a rooted extension returns an actually
realized catalogue entry. A geometric exclusion may eliminate that entry. -/
theorem matched_realizable {n k} {hk : 0 < k} {bank : Array Shape}
    {root : Graph n k} {r : Row k} (matches : Matches hk bank (fullEdge root r))
    (actual : Realizable (fullEdge root r)) :
    ∃ (idx : Nat) (shape : Shape), bank[idx]? = some shape ∧
      Realizable (packed hk shape.size shape.word) := by
  obtain ⟨id,shape,selected,v,c,good⟩ := matches
  exact ⟨id,shape,selected,restrict_realization (inducedEmbedding (fullEdge_comm root r) good) actual⟩

end Erdos132.HereditaryColour

#print axioms Erdos132.HereditaryColour.inducedEmbedding
#print axioms Erdos132.HereditaryColour.matched_realizable
