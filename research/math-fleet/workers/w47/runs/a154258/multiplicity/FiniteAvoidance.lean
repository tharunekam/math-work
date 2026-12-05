module

prelude
public import Init.Data.List.Perm
public import Init.Data.List.Sublist
public import Init.Data.List.Pairwise
public import Init.Omega
import Init.RCases

@[expose] public section
namespace A154258.Multiplicity.Core

private theorem split_length {α : Type} (p : α → Bool) (xs : List α) :
    (xs.filter p).length + (xs.filter fun x => !(p x)).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases h : p x <;> simp [h] <;> omega

/-- Removing any prescribed finite set of summands loses at most that many
witnesses when the summand coordinates are pairwise distinct. -/
theorem avoid_finitely_many {α : Type} (key : α → Nat) (bad : List Nat)
    (xs : List α) (K : Nat) (hu : (xs.map key).Nodup)
    (hsize : K+bad.length < xs.length) :
    ∃ ys : List α, K < ys.length ∧ (ys.map key).Nodup ∧
      ∀ y ∈ ys, y ∈ xs ∧ key y ∉ bad := by
  let hit : α → Bool := fun x => decide (key x ∈ bad)
  let keep := xs.filter (fun x => !(hit x))
  let drop := xs.filter hit
  have hds : ((drop.map key)).Nodup := List.Nodup.sublist (List.filter_sublist.map key) hu
  have hs : drop.map key ⊆ bad := by
    intro p hp
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hp
    exact of_decide_eq_true (List.mem_filter.mp hx).2
  have hdl : drop.length ≤ bad.length := by
    simpa only [List.length_map] using hds.length_le_of_subset hs
  have hsum : drop.length + keep.length = xs.length := split_length hit xs
  refine ⟨keep,by omega,List.Nodup.sublist (List.filter_sublist.map key) hu,?_⟩
  intro y hy
  obtain ⟨hy0,hyn⟩ := List.mem_filter.mp hy
  refine ⟨hy0,?_⟩
  intro hb
  have hh : hit y = true := decide_eq_true hb
  simp [hh] at hyn

end A154258.Multiplicity.Core

#print axioms A154258.Multiplicity.Core.avoid_finitely_many
