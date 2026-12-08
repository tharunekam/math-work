import DeletionEdgeLists
import ProjectDeletionRows

namespace Erdos132.SixColourFacets

/-- Deleting a vertex can only remove edges of a given length. -/
theorem surviving_le_original {α : Type} [DecidableEq α] (v : α) (es : List (α × α)) :
    survivingEdges v es ≤ es.length := by
  induction es with
  | nil => simp [survivingEdges]
  | cons a es ih =>
    have one : survivesEdge v a ≤ 1 := by unfold survivesEdge; split <;> decide
    change survivesEdge v a + (es.map (survivesEdge v)).sum ≤ es.length+1
    change (es.map (survivesEdge v)).sum ≤ es.length at ih
    omega

private theorem sum_perm_nat {xs ys : List Nat} (p : xs.Perm ys) : xs.sum=ys.sum := by
  induction p with
  | nil => rfl
  | cons a _ ih => simp only [List.sum_cons,ih]
  | swap a b xs => simp only [List.sum_cons,Nat.add_left_comm]
  | trans _ _ h₁ h₂ => exact h₁.trans h₂

/-- Unordered edge data at thirteen vertices contradicts the twelve-point
classification as soon as each deletion's histogram is one of its spectra.
The finite candidate lists do not appear among the hypotheses. -/
theorem no_thirteen_classified_edges {α : Type} [DecidableEq α] (vs : List α)
    (unique : vs.Nodup) (size : vs.length=13) (rare : List (α × α))
    (valid : ∀ p ∈ rare, p.1 ∈ vs ∧ p.2 ∈ vs ∧ p.1 ≠ p.2)
    (q : Fin 7) (r : Fin 14) (five : 5 ≤ q.val) (positive : 1 ≤ r.val)
    (count : rare.length=r.val) (other : List (List (α × α)))
    (heavy : ∀ es ∈ other, 14 ≤ es.length) (mass : r.val + (other.map List.length).sum ≤ 78)
    (classified : ∀ v ∈ vs, ∃ row ∈ spectra12, ∃ ordered : List (List (α × α)),
      ordered.Perm other ∧ survivingEdges v rare ∈ row ∧
      row.erase (survivingEdges v rare) = List.replicate (6-q.val) 0 ++ ordered.map (survivingEdges v)) :
    False := by
  apply no_thirteen_edge_list vs unique size rare valid q r five positive count
  intro v hv
  obtain ⟨row,listed,order,perm,seen,hist⟩ := classified v hv
  let pairs := order.map (fun es => (survivingEdges v es,es.length))
  have low : survivingEdges v rare ≤ r.val := count ▸ surviving_le_original v rare
  apply project_thirteen q.val r.val (survivingEdges v rare) row pairs listed seen low
  · simpa only [pairs,List.map_map,Function.comp_def] using hist
  · intro p hp
    obtain ⟨es,he,rfl⟩ := List.mem_map.mp hp
    exact ⟨surviving_le_original v es,heavy es (perm.subset he)⟩
  · simpa only [pairs,List.map_map,Function.comp_def,sum_perm_nat (perm.map List.length)] using mass

/-- The fourteen-vertex obstruction for an actual rare edge class and a
largest heavy edge class after every classified thirteen-point deletion. -/
theorem no_fourteen_classified_edges {α : Type} [DecidableEq α] (vs : List α)
    (unique : vs.Nodup) (size : vs.length=14) (rare high : List (α × α))
    (vr : ∀ p ∈ rare, p.1 ∈ vs ∧ p.2 ∈ vs ∧ p.1 ≠ p.2)
    (vh : ∀ p ∈ high, p.1 ∈ vs ∧ p.2 ∈ vs ∧ p.1 ≠ p.2)
    (r : Fin 15) (m : Fin 32) (pos : 1 ≤ r.val) (common : 15 ≤ m.val)
    (budget : r.val+m.val+60 ≤ 91) (cr : rare.length=r.val) (ch : high.length=m.val)
    (other : List (List (α × α))) (heavy : ∀ es ∈ other, 15 ≤ es.length ∧ es.length ≤ m.val)
    (mass : r.val + m.val + (other.map List.length).sum ≤ 91)
    (classified : ∀ v ∈ vs, ∃ row ∈ spectra13, ∃ ordered : List (List (α × α)),
      ordered.Perm other ∧ survivingEdges v rare ∈ row ∧
      survivingEdges v high ∈ row.erase (survivingEdges v rare) ∧
      (row.erase (survivingEdges v rare)).erase (survivingEdges v high) = ordered.map (survivingEdges v)) :
    False := by
  apply no_fourteen_edge_lists vs unique size rare high vr vh r m pos common budget cr ch
  intro v hv
  obtain ⟨row,listed,order,perm,rare_seen,high_seen,hist⟩ := classified v hv
  let pairs := order.map (fun es => (survivingEdges v es,es.length))
  have low : survivingEdges v rare ≤ r.val := cr ▸ surviving_le_original v rare
  have top : survivingEdges v high ≤ m.val := ch ▸ surviving_le_original v high
  apply project_fourteen r.val m.val (survivingEdges v rare) (survivingEdges v high) row pairs
    listed rare_seen high_seen low top
  · simpa only [pairs,List.map_map,Function.comp_def] using hist
  · intro p hp
    obtain ⟨es,he,rfl⟩ := List.mem_map.mp hp
    exact ⟨surviving_le_original v es,heavy es (perm.subset he)⟩
  · simpa only [pairs,List.map_map,Function.comp_def,sum_perm_nat (perm.map List.length)] using mass

end Erdos132.SixColourFacets
#print axioms Erdos132.SixColourFacets.surviving_le_original
#print axioms Erdos132.SixColourFacets.no_thirteen_classified_edges
#print axioms Erdos132.SixColourFacets.no_fourteen_classified_edges
