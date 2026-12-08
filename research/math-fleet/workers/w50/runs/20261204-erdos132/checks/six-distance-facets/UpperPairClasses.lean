import DeletionEdgeLists

namespace Erdos132.SixColourFacets

/-- Each unordered edge is oriented by the original order of the vertex list. -/
def upperPairs {α : Type} : List α → List (α × α)
  | [] => []
  | x::xs => xs.map (fun y => (x,y)) ++ upperPairs xs

private def triangle : Nat → Nat
  | 0 => 0
  | n+1 => n+triangle n

private theorem upperPairs_size {α : Type} (vs : List α) :
    (upperPairs vs).length=triangle vs.length := by
  induction vs with
  | nil => rfl
  | cons x xs ih => simp [upperPairs,triangle,ih]

theorem upperPairs_valid {α : Type} {vs : List α} (nd : vs.Nodup) {p : α × α} (hp : p ∈ upperPairs vs) :
    p.1 ∈ vs ∧ p.2 ∈ vs ∧ p.1 ≠ p.2 := by
  induction vs with
  | nil => simp [upperPairs] at hp
  | cons x xs ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
    rcases List.mem_append.mp hp with first | past
    · obtain ⟨y,hy,rfl⟩ := List.mem_map.mp first
      exact ⟨by simp,List.mem_cons_of_mem _ hy,fun (eq : x=y) => fresh (eq.symm ▸ hy)⟩
    · obtain ⟨a,b,c⟩ := ih tail past
      exact ⟨List.mem_cons_of_mem _ a,List.mem_cons_of_mem _ b,c⟩

theorem upperPairs_filter {α : Type} (vs : List α) (keep : α → Bool) :
    upperPairs (vs.filter keep) = (upperPairs vs).filter (fun p => keep p.1 && keep p.2) := by
  induction vs with
  | nil => rfl
  | cons x xs ih =>
    by_cases h : keep x = true
    · simp [upperPairs,h,ih,List.filter_map,Function.comp_def]
    · have no : keep x = false := by cases h' : keep x <;> simp_all
      simp [upperPairs,no,ih,List.filter_map,Function.comp_def]

def colouredClass {α β : Type} [DecidableEq β] (vs : List α) (colour : α × α → β) (c : β) :
    List (α × α) := (upperPairs vs).filter (fun p => decide (colour p=c))

private theorem filtered_survivors {α : Type} [DecidableEq α] (v : α) (edges : List (α × α)) :
    survivingEdges v edges = (edges.filter (fun p => decide (p.1 ≠ v) && decide (p.2 ≠ v))).length := by
  induction edges with
  | nil => rfl
  | cons p ps ih =>
    change survivesEdge v p + survivingEdges v ps = _
    by_cases a : p.1=v <;> by_cases b : p.2=v <;>
      simp [survivesEdge,a,b,Ne.symm,ih,Nat.add_comm]

/-- Deleting v before measuring the geometric distances gives exactly the
surviving original edges of that distance. -/
theorem colour_after_deletion {α β : Type} [DecidableEq α] [DecidableEq β]
    (vs : List α) (colour : α × α → β) (c : β) (v : α) :
    survivingEdges v (colouredClass vs colour c) =
      (colouredClass (vs.filter (fun x => decide (x ≠ v))) colour c).length := by
  rw [filtered_survivors]
  unfold colouredClass
  rw [upperPairs_filter,List.filter_filter,List.filter_filter]
  congr 1
  apply List.filter_congr
  intro p _
  simp only [Bool.and_comm]

private theorem filtered_budget {α β : Type} [DecidableEq β] (f : α → β)
    (pal : List β) (unique : pal.Nodup) (edges : List α) :
    (pal.map (fun c => (edges.filter (fun e => decide (f e=c))).length)).sum ≤ edges.length := by
  induction pal generalizing edges with
  | nil => simp
  | cons c cs ih =>
    obtain ⟨fresh,nd⟩ := List.nodup_cons.mp unique
    let rest := edges.filter (fun e => !(decide (f e=c)))
    have budget := ih nd rest
    have same : cs.map (fun k => (rest.filter (fun e => decide (f e=k))).length) =
        cs.map (fun k => (edges.filter (fun e => decide (f e=k))).length) := by
      apply List.map_congr_left
      intro k hk
      have ne : k ≠ c := fun eq => fresh (eq ▸ hk)
      unfold rest
      rw [List.filter_filter]
      congr 1
      apply List.filter_congr
      intro e _
      by_cases ek : f e = k <;> simp [ek,ne]
    rw [same] at budget
    have total := List.length_eq_countP_add_countP (fun e => decide (f e=c)) (l:=edges)
    simp only [List.countP_eq_length_filter] at total
    have pred : (fun e => decide (¬ (decide (f e=c)) = true)) =
        (fun e => !(decide (f e=c))) := by
      funext e
      by_cases h : f e=c <;> simp [h]
    rw [pred] at total
    simp only [List.map_cons,List.sum_cons]
    change _ ≤ edges.length
    change _ ≤ (edges.filter (fun e => !(decide (f e=c)))).length at budget
    omega

/-- Distinct measured distance labels cannot consume more than all unordered edges. -/
theorem colour_budget {α β : Type} [DecidableEq β] (vs : List α) (colour : α × α → β)
    (palette : List β) (unique : palette.Nodup) :
    ((palette.map (colouredClass vs colour)).map List.length).sum ≤ (upperPairs vs).length := by
  simpa only [List.map_map,Function.comp_def,colouredClass] using filtered_budget colour palette unique (upperPairs vs)

theorem colour_budget_13 {α β : Type} [DecidableEq β] (vs : List α) (size : vs.length=13)
    (colour : α × α → β) (palette : List β) (unique : palette.Nodup) :
    ((palette.map (colouredClass vs colour)).map List.length).sum ≤ 78 := by
  have h := colour_budget vs colour palette unique
  rw [upperPairs_size,size] at h
  exact h

theorem colour_budget_14 {α β : Type} [DecidableEq β] (vs : List α) (size : vs.length=14)
    (colour : α × α → β) (palette : List β) (unique : palette.Nodup) :
    ((palette.map (colouredClass vs colour)).map List.length).sum ≤ 91 := by
  have h := colour_budget vs colour palette unique
  rw [upperPairs_size,size] at h
  exact h

end Erdos132.SixColourFacets
#print axioms Erdos132.SixColourFacets.upperPairs_valid
#print axioms Erdos132.SixColourFacets.colour_after_deletion
#print axioms Erdos132.SixColourFacets.colour_budget_13
#print axioms Erdos132.SixColourFacets.colour_budget_14
