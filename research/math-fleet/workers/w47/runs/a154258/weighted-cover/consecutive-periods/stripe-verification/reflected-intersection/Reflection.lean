module
prelude
public import Init.Data.List.Perm
public import Init.Data.List.Pairwise
public import Init.Data.List.Nat.Perm
public import Init.Omega
import Init.RCases
public section

namespace A154258.Reflection

universe u
variable {α : Type u}

private theorem mapNodup (r : α → α) (inj : ∀ {x y}, r x = r y → x = y)
    {l : List α} (h : l.Nodup) : (l.map r).Nodup := by
  induction l with
  | nil => exact List.Pairwise.nil
  | cons a l ih =>
    have h' := List.nodup_cons.mp h
    apply List.nodup_cons.mpr
    refine ⟨?_, ih h'.2⟩
    intro hm
    obtain ⟨b, hb, he⟩ := List.mem_map.mp hm
    have eq := inj he
    exact h'.1 (eq ▸ hb)

private theorem appendNodup {l m : List α} (hl : l.Nodup) (hm : m.Nodup)
    (apart : ∀ {x}, x ∈ l → x ∈ m → False) : (l ++ m).Nodup := by
  induction l with
  | nil => exact hm
  | cons a l ih =>
    obtain ⟨havoids, hrest⟩ := List.nodup_cons.mp hl
    apply List.nodup_cons.mpr
    constructor
    · intro ha
      rcases List.mem_append.mp ha with hi | hi
      · exact havoids hi
      · exact apart (List.mem_cons_self ..) hi
    · exact ih hrest (fun he => apart (List.mem_cons_of_mem _ he))

/-- A reflection preserving an intersection and taking each selected point
outside the selected list doubles the number of distinct intersection points. -/
theorem double_le_intersection (r : α → α) (inv : ∀ x, r (r x) = x)
    (points intersection : List α) (unique : points.Nodup)
    (inside : points ⊆ intersection)
    (preserves : ∀ {x}, x ∈ intersection → r x ∈ intersection)
    (outside : ∀ {x}, x ∈ points → r x ∉ points) :
    2 * points.length ≤ intersection.length := by
  have inj : ∀ {x y}, r x = r y → x = y := by
    intro x y h
    have h' := congrArg r h
    simpa only [inv] using h'
  have hd : (points ++ points.map r).Nodup := by
    apply appendNodup unique (mapNodup r inj unique)
    intro x hx hy
    obtain ⟨y, hmem, he⟩ := List.mem_map.mp hy
    exact outside hmem (he ▸ hx)
  have hs : points ++ points.map r ⊆ intersection := by
    intro y hy
    rcases List.mem_append.mp hy with h | h
    · exact inside h
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp h
      exact preserves (inside hx)
  have result := hd.length_le_of_subset hs
  simp only [List.length_append, List.length_map] at result
  omega

theorem at_most_two_of_four (r : α → α) (inv : ∀ x, r (r x) = x)
    (points intersection : List α) (unique : points.Nodup)
    (inside : points ⊆ intersection)
    (preserves : ∀ {x}, x ∈ intersection → r x ∈ intersection)
    (outside : ∀ {x}, x ∈ points → r x ∉ points)
    (capacity : intersection.length ≤ 4) : points.length ≤ 2 := by
  have := double_le_intersection r inv points intersection unique inside preserves outside
  omega

/-- An admissible index phase cannot be preserved in both coordinates by
reflection of two ternary lifts. The squared coordinate uses exponent 2t. -/
theorem phase_excludes_reflection (h g i₁ i₂ j₁ j₂ : Nat)
    (eligible : ¬ (h % 3 = 0 ∧ g % 3 = 0)) :
    ((2*h + 12*i₁) + (2*h + 12*i₂)) % 3 ≠ 0 ∨
    (2*(2*g + 12*j₁) + 2*(2*g + 12*j₂)) % 3 ≠ 0 := by
  omega

end A154258.Reflection

#print axioms A154258.Reflection.double_le_intersection
#print axioms A154258.Reflection.at_most_two_of_four
#print axioms A154258.Reflection.phase_excludes_reflection

