module
prelude
public import W868Draft.SevenCatalogueStep

@[expose] public section
namespace W868.SevenFamily

private theorem spare (a b : Fin 3 → V) : ∃ k : V, ∀ t, k ≠ a t ∧ k ≠ b t := by
  let bad := (List.finRange 3).map a ++ (List.finRange 3).map b
  have outside : ∃ k : V, k ∉ bad := by
    apply Classical.byContradiction
    intro h
    have subset : List.finRange 7 ⊆ bad := by
      intro x _
      exact Classical.byContradiction (fun hx => h ⟨x,hx⟩)
    have lengths := (List.nodup_finRange 7).length_le_of_subset subset
    simp [bad] at lengths
  obtain ⟨k,hk⟩ := outside
  refine ⟨k,?_⟩
  intro t
  constructor
  · rintro rfl
    exact hk (List.mem_append_left _ (List.mem_map.mpr ⟨t,List.mem_finRange t,rfl⟩))
  · rintro rfl
    exact hk (List.mem_append_right _ (List.mem_map.mpr ⟨t,List.mem_finRange t,rfl⟩))

/-- Three independent attachments each exclude at most two of seven proper
colourings. A remaining colouring has a missing colour for every attachment. -/
theorem extend_three (R : V → V → Prop) (N : Fin 3 → V → Prop) (family : HasFamily R)
    (free : ∀ x i j k, N x i → N x j → N x k → R i j → R i k → R j k → False) :
    ∃ (f : V → Colour) (g : Fin 3 → Colour),
      (∀ i j, R i j → f i ≠ f j) ∧ ∀ x v, N x v → f v ≠ g x := by
  classical
  obtain ⟨f,proper,rule⟩ := family
  have candidate (x : Fin 3) : ∃ a b : V, ∀ k : V, k ≠ a → k ≠ b →
      ∃ t : Colour, ∀ v : V, N x v → f k v ≠ t := by
    obtain ⟨s,hs⟩ := pack_bits (fun v => decide (N x v))
    have mem (v : V) : contains s v ↔ N x v := by simp [contains,hs]
    have safe : TriangleFreeOn R s :=
      fun i j k hi hj hk => free x i j k ((mem i).mp hi) ((mem j).mp hj) ((mem k).mp hk)
    obtain ⟨a,b,h⟩ := rule s safe
    refine ⟨a,b,?_⟩
    intro k ka kb
    obtain ⟨t,ht⟩ := h k ka kb
    exact ⟨t,fun v hv => ht v ((mem v).mpr hv)⟩
  let a (x : Fin 3) : V := Classical.choose (candidate x)
  let b (x : Fin 3) : V := Classical.choose (Classical.choose_spec (candidate x))
  obtain ⟨k,off⟩ := spare a b
  have options (x : Fin 3) : ∃ t : Colour, ∀ v : V, N x v → f k v ≠ t :=
    Classical.choose_spec (Classical.choose_spec (candidate x)) k (off x).1 (off x).2
  exact ⟨f k,fun x => Classical.choose (options x),proper k,fun x => Classical.choose_spec (options x)⟩

end W868.SevenFamily

#print axioms W868.SevenFamily.extend_three
