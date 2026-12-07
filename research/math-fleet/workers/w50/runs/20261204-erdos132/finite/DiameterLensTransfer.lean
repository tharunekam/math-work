module
prelude
public import DiameterLensTable
public import FieldQuota
public section

namespace Erdos132.DiameterLens

private theorem fixed_filter {xs ys : List Nat} (h : xs.Sublist ys) (p : Nat → Bool)
    (fixed : ∀ a ∈ xs, p a = true) : xs.Sublist (ys.filter p) := by
  have h' := List.Sublist.filter p h
  rwa [List.filter_eq_self.mpr fixed] at h'

private theorem nineChoices_eq (n : Nat) (xs : List Nat) :
    nineChoices n xs = Erdos132.FieldQuota.choices n xs := by
  induction xs generalizing n with
  | nil => cases n <;> rfl
  | cons x xs ih =>
    cases n with
    | zero => rfl
    | succ n => simp only [nineChoices,Erdos132.FieldQuota.choices,ih]

private theorem clique_of_edges {ws : List Nat} (nd : ws.Nodup)
    (edges : ∀ i ∈ ws, ∀ j ∈ ws, i≠j → adjacent i j=true) : clique ws=true := by
  induction ws with
  | nil => rfl
  | cons a xs ih =>
    obtain ⟨fresh,distinct⟩ := List.nodup_cons.mp nd
    apply Bool.and_eq_true_iff.mpr
    constructor
    · apply List.all_eq_true.mpr
      intro j hj
      exact edges a (by simp) j (by simp [hj]) (fun eq => fresh (eq.symm ▸ hj))
    · apply ih distinct
      intro i hi j hj ne
      exact edges i (by simp [hi]) j (by simp [hj]) ne

/-- Every sorted nine-site clique in the original 42-position chart has exactly ten
unordered squared-four edges once the two diameter endpoints are included. -/
theorem nine_clique_fours {ws : List Nat} (ordered : ws.Sublist (List.range 42))
    (nd : ws.Nodup) (nine : ws.length=9)
    (edges : ∀ i ∈ ws, ∀ j ∈ ws, i≠j → adjacent i j=true) : fours ws=10 := by
  have high : ws.Sublist core := by
    apply fixed_filter ordered
    intro i hi
    have remain : (ws.erase i).Sublist (neighbours i) := by
      apply fixed_filter (List.erase_sublist.trans ordered)
      intro j hj
      obtain ⟨different,member⟩ := nd.mem_erase_iff.mp hj
      exact edges i hi j member (Ne.symm different)
    have eight := remain.length_le
    rw [List.length_erase_of_mem hi,nine] at eight
    exact decide_eq_true eight
  have chosen := Erdos132.FieldQuota.choices_of_sublist high
  rw [nine,← nineChoices_eq] at chosen
  have counted := List.all_eq_true.mp four_multiplicity ws
    (List.mem_filter.mpr ⟨chosen,clique_of_edges nd edges⟩)
  exact beq_iff_eq.mp counted

end Erdos132.DiameterLens
#print axioms Erdos132.DiameterLens.nine_clique_fours
