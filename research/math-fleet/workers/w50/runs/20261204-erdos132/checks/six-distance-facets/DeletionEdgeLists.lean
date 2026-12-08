import DeletionLists

namespace Erdos132.SixColourFacets

private def hit {α : Type} [DecidableEq α] (a v : α) : Nat := if v = a then 1 else 0

/-- Contribution of one unordered edge to the multiplicity after removing v. -/
def survivesEdge {α : Type} [DecidableEq α] (v : α) (p : α × α) : Nat :=
  if v = p.1 ∨ v = p.2 then 0 else 1

def survivingEdges {α : Type} [DecidableEq α] (v : α) (edges : List (α × α)) : Nat :=
  (edges.map (survivesEdge v)).sum

private theorem sum_hit_zero {α : Type} [DecidableEq α] (a : α) (vs : List α)
    (absent : a ∉ vs) : (vs.map (hit a)).sum = 0 := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    have ne : v ≠ a := fun e => absent (by simp [e])
    have rest : a ∉ vs := fun h => absent (by simp [h])
    simp [hit,ne,ih rest]

private theorem sum_hit_one {α : Type} [DecidableEq α] (a : α) (vs : List α)
    (unique : vs.Nodup) (mem : a ∈ vs) : (vs.map (hit a)).sum = 1 := by
  induction vs with
  | nil => simp at mem
  | cons v vs ih =>
    obtain ⟨fresh,nd⟩ := List.nodup_cons.mp unique
    by_cases e : v = a
    · subst v
      simp [hit,sum_hit_zero a vs fresh]
    · have member : a ∈ vs := (List.mem_cons.mp mem).resolve_left (Ne.symm e)
      simp [hit,e,ih nd member]

private theorem partition_edge {α : Type} [DecidableEq α] (vs : List α) (a b : α)
    (distinct : a ≠ b) :
    (vs.map (fun v => survivesEdge v (a,b))).sum +
    (vs.map (hit a)).sum + (vs.map (hit b)).sum = vs.length := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons]
    have head : survivesEdge v (a,b) + hit a v + hit b v = 1 := by
      by_cases va : v=a
      · subst v
        simp [survivesEdge,hit,distinct]
      · by_cases vb : v=b
        · subst v
          simp [survivesEdge,hit,distinct.symm]
        · simp [survivesEdge,hit,va,vb]
    omega

private theorem sum_map_add {α : Type} (vs : List α) (f g : α → Nat) :
    (vs.map (fun v => f v + g v)).sum = (vs.map f).sum + (vs.map g).sum := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    simp only [List.map_cons,List.sum_cons]
    omega

/-- Each edge of the prescribed length occurs once in all vertex deletions
except the deletions of its own two endpoints. Edges may have either orientation. -/
theorem all_deletions_sum {α : Type} [DecidableEq α] (vs : List α) (unique : vs.Nodup)
    (edges : List (α × α)) (valid : ∀ p ∈ edges, p.1 ∈ vs ∧ p.2 ∈ vs ∧ p.1 ≠ p.2) :
    (vs.map (fun v => survivingEdges v edges)).sum = (vs.length - 2) * edges.length := by
  induction edges with
  | nil =>
    have zero (ws : List α) : (ws.map (fun _ => (0 : Nat))).sum = 0 := by
      induction ws with
      | nil => rfl
      | cons v ws this => simpa using this
    simpa [survivingEdges] using zero vs
  | cons p es ih =>
    obtain ⟨first,second,ne⟩ := valid p (by simp)
    have tail := ih (fun e h => valid e (by simp [h]))
    have part := partition_edge vs p.1 p.2 ne
    rw [sum_hit_one p.1 vs unique first,sum_hit_one p.2 vs unique second] at part
    have contribution : (vs.map (fun v => survivesEdge v p)).sum = vs.length-2 := by
      have eq : (p.1,p.2) = p := rfl
      rw [eq] at part
      omega
    change (vs.map (fun v => survivesEdge v p + survivingEdges v es)).sum = _
    rw [sum_map_add,contribution,tail,List.length_cons,Nat.mul_succ]
    omega

/-- On thirteen sites the numerical obstruction applies directly to the
list of all edges of the selected rare length. -/
theorem no_thirteen_edge_list {α : Type} [DecidableEq α] (vs : List α)
    (unique : vs.Nodup) (size : vs.length=13) (edges : List (α × α))
    (valid : ∀ p ∈ edges, p.1 ∈ vs ∧ p.2 ∈ vs ∧ p.1 ≠ p.2)
    (q : Fin 7) (r : Fin 14) (five : 5 ≤ q.val) (positive : 1 ≤ r.val)
    (count : edges.length=r.val)
    (covered : ∀ v ∈ vs, survivingEdges v edges ∈ candidates13 q.val r.val) : False := by
  apply no_thirteen_deletion_list q r five positive (vs.map (fun v => survivingEdges v edges))
  · simpa using size
  · simpa [size,count] using all_deletions_sum vs unique edges valid
  · intro x hx
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hx
    exact covered v hv

/-- The rare and largest common edge classes on fourteen sites are obstructed
when every vertex deletion has one of the allowed pairs of multiplicities. -/
theorem no_fourteen_edge_lists {α : Type} [DecidableEq α] (vs : List α)
    (unique : vs.Nodup) (size : vs.length=14) (rare heavy : List (α × α))
    (vr : ∀ p ∈ rare, p.1 ∈ vs ∧ p.2 ∈ vs ∧ p.1 ≠ p.2)
    (vh : ∀ p ∈ heavy, p.1 ∈ vs ∧ p.2 ∈ vs ∧ p.1 ≠ p.2)
    (r : Fin 15) (m : Fin 32) (positive : 1 ≤ r.val) (common : 15 ≤ m.val)
    (budget : r.val+m.val+60 ≤ 91) (cr : rare.length=r.val) (cm : heavy.length=m.val)
    (covered : ∀ v ∈ vs, (survivingEdges v rare,survivingEdges v heavy) ∈ candidates14 r.val m.val) :
    False := by
  let values := vs.map (fun v => (survivingEdges v rare,survivingEdges v heavy))
  apply no_fourteen_deletion_list r m positive common budget values
  · simpa [values] using size
  · simpa [values,List.map_map,Function.comp_def,size,cr] using all_deletions_sum vs unique rare vr
  · simpa [values,List.map_map,Function.comp_def,size,cm] using all_deletions_sum vs unique heavy vh
  · intro z hz
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hz
    exact covered v hv

end Erdos132.SixColourFacets

#print axioms Erdos132.SixColourFacets.all_deletions_sum
#print axioms Erdos132.SixColourFacets.no_thirteen_edge_list
#print axioms Erdos132.SixColourFacets.no_fourteen_edge_lists
