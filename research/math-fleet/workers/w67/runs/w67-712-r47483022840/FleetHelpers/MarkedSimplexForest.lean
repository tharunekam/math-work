import FleetHelpers.SimplexResidueHost

namespace FleetHelpers.MarkedSimplexForest
open Finset
variable {α : Type*} [DecidableEq α]

def marked (I : Finset α) (a : α → ℕ) := I.filter (fun x => 2≤a x)

def linked (M : Finset α) (parent : α → α) (level : α → ℕ) :=
  M.filter (fun x => parent x∈M ∧ level (parent x)<level x)

/-- Every nonempty set of marks contains a lowest-level mark, whose parent is outside the
induced directed forest. Parent edges are counted at their children. -/
theorem linked_card (M : Finset α) (parent : α → α) (level : α → ℕ) (hm : M.Nonempty) :
    (linked M parent level).card+1≤M.card := by
  classical
  let P := fun u : ℕ => ∃ x∈M,level x=u
  have hp : ∃ u,P u := by obtain ⟨x,hx⟩:=hm; exact ⟨level x,x,hx,rfl⟩
  obtain ⟨x,hx,hmin⟩ := Nat.find_spec hp
  have sub : linked M parent level ⊆ M.erase x := by
    intro y hy
    obtain ⟨hyM,hpM,down⟩ := mem_filter.mp hy
    apply mem_erase.mpr
    refine ⟨?_,hyM⟩
    rintro rfl
    have mn := Nat.find_min' hp (show P (level (parent x)) from ⟨parent x,hpM,rfl⟩)
    omega
  have cnt := card_le_card sub
  rw [card_erase_of_mem hx] at cnt
  have pos := card_pos.mpr hm
  omega

theorem charged_forest (I : Finset α) (a : α → ℕ) (parent : α → α) (level : α → ℕ) {r : ℕ}
    (cap : ∀ x∈I,a x≤r) (excess : 2≤∑ x∈I,a x) :
    2*r*(1+(linked (marked I a) parent level).card) ≤
      ∑ x∈I, (2*a x+a x*(r-a x)) := by
  classical
  let M := marked I a
  by_cases empty : M=∅
  · have h := FleetHelpers.SimplexResidueHost.charge I a cap excess
    change 2*r*(1+(linked M parent level).card) ≤ _
    rw [empty]
    simpa [linked] using h
  · have non := Finset.nonempty_iff_ne_empty.mpr empty
    have edge := linked_card M parent level non
    have li : 1+(linked M parent level).card≤M.card := by omega
    have sub : M⊆I := filter_subset _ _
    have bound (x : α) (hx : x∈M) : 2*r ≤ 2*a x+a x*(r-a x) := by
      have sm := cap x (sub hx)
      have two := (mem_filter.mp hx).2
      calc
        2*r=2*a x+2*(r-a x) := by rw [← Nat.mul_add,Nat.add_sub_of_le sm]
        _ ≤ _ := Nat.add_le_add_left (Nat.mul_le_mul_right _ two) _
    calc
      _ ≤ (2*r)*M.card := Nat.mul_le_mul_left _ li
      _ = ∑ _x∈M,2*r := by simp [Nat.mul_comm]
      _ ≤ ∑ x∈M,(2*a x+a x*(r-a x)) := sum_le_sum bound
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => Nat.zero_le _)

/-- Number a facet by the two omitted positions i<j. Each nonroot pair moves to one sharing a
position and of strictly lower level. The root is the omitted pair (0,1). -/
def parent (p : ℕ×ℕ) : ℕ×ℕ := if p.1=0 then (0,1) else (0,p.2)

def level (p : ℕ×ℕ) : ℕ := p.1+p.2

theorem parent_valid {i j v : ℕ} (pre : i<j) (bound : j<v) (root : (i,j)≠(0,1)) :
    let q := parent (i,j)
    q.1<q.2 ∧ q.2<v ∧ level q<level (i,j) ∧
      (q.1=i ∨ q.1=j ∨ q.2=i ∨ q.2=j) := by
  by_cases h : i=0
  · subst i
    have ne : j≠1 := fun eq => root (by rw [eq])
    simp [parent,level] <;> omega
  · simp [parent,level,h] <;> omega

end FleetHelpers.MarkedSimplexForest
