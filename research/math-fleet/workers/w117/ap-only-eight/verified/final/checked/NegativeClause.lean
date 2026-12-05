import Init

namespace W117Learned

theorem negativeClause (cells : List Nat) (f : Nat → Bool)
    (hex : ¬ ∀ x ∈ cells, f x = true) :
    (cells.map (fun x => (x, false))).any (fun l => f l.1 == l.2) = true := by
  apply List.any_eq_true.mpr
  obtain ⟨x, hx⟩ := Classical.not_forall.mp hex
  have hmem : x ∈ cells := by
    apply Classical.byContradiction
    intro hm
    exact hx (fun hx' => False.elim (hm hx'))
  have hblue : f x = false := by
    cases h : f x with
    | true => exact False.elim (hx (fun _ => h))
    | false => rfl
  exact ⟨(x, false), List.mem_map.mpr ⟨x, hmem, rfl⟩, by simp [hblue]⟩

end W117Learned
#print axioms W117Learned.negativeClause
