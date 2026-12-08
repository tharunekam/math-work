module
prelude
public import CoreActualMarkedBox
public import Init.Data.List.Count
public import Init.Data.List.Perm
public import Init.ByCases
public import Init.RCases

public section

namespace E138Regularity.PhysicalProbeSampling

/-- An arbitrary enumeration may contain empty bookkeeping cells. If
the original set is nonempty, a genuinely nonempty physical cell attains
the original marked density even in the presence of those cells. -/
theorem core_nonempty_physical_box {X : Type} (mark : X → Bool)
    (boxes : List (List X)) (original : List X) (nonempty : 0<original.length)
    (cover : boxes.flatten.Perm original) (num den : Nat)
    (density : original.length*num≤original.countP mark*den) :
    ∃ b ∈ boxes, b≠[] ∧ b.length*num≤b.countP mark*den := by
  let keep := fun b : List X => !b.isEmpty
  have eqFlat (L : List (List X)) : (L.filter keep).flatten=L.flatten := by
    induction L with
    | nil => rfl
    | cons b L ih =>
      cases b with
      | nil => simpa [keep] using ih
      | cons h t => simp [keep] at ih ⊢; exact ih
  cases eq : boxes.filter keep with
  | nil =>
    have size := cover.length_eq
    rw [←eqFlat boxes,eq] at size
    exact False.elim (Nat.not_lt_of_ge (Nat.le_of_eq size.symm) nonempty)
  | cons b bs =>
    have valid : (b::bs).flatten.Perm original := by
      rw [←eq,eqFlat]
      exact cover
    obtain ⟨a,mem,good⟩ := core_actual_marked_box mark b bs original valid num den density
    have kept : a ∈ boxes.filter keep := eq.symm ▸ mem
    obtain ⟨present,test⟩ := List.mem_filter.mp kept
    refine ⟨a,present,?_,good⟩
    intro empty
    subst a
    change false=true at test
    contradiction

end E138Regularity.PhysicalProbeSampling
