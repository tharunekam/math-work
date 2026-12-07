import FleetHelpers.ReturnPathPrice

namespace FleetHelpers.ReturnPathMatching

theorem remaining_face {wrongA wrongB paidA paidB : Prop} {z ma mb : ℝ}
    (hcover : wrongA ∨ wrongB ∨ paidA ∨ paidB)
    (hA : wrongA → z ≤ ma) (hB : wrongB → z ≤ mb)
    (hexp : max ma mb < z) : paidA ∨ paidB := by
  rcases hcover with ha | hb | ha | hb
  · exact False.elim ((not_lt_of_ge (le_trans (hA ha) (le_max_left _ _))) hexp)
  · exact False.elim ((not_lt_of_ge (le_trans (hB hb) (le_max_right _ _))) hexp)
  · exact Or.inl ha
  · exact Or.inr hb

def faceCost {A B : Type*} (pa : A → ℝ) (pb : B → ℝ) (la lb : ℝ)
    (f : (A × B) × (Sum A B)) : ℝ :=
  pa f.1.1 * pb f.1.2 * Sum.elim (fun w => la * pa w) (fun b => lb * pb b) f.2

theorem directional_price {A B : Type*} [DecidableEq A] [DecidableEq B]
    (edges : Finset (A × B)) (faces : Finset ((A × B) × (Sum A B)))
    (pa : A → ℝ) (pb : B → ℝ) (la lb : ℝ)
    (hpa : ∀ a, 0 ≤ pa a) (hpb : ∀ d, 0 ≤ pb d) (hla : 0 ≤ la) (hlb : 0 ≤ lb)
    (w : A × B → A) (b : A × B → B)
    (paid : ∀ e ∈ edges, (e, Sum.inl (w e)) ∈ faces ∨ (e, Sum.inr (b e)) ∈ faces) :
    edges.sum (fun e => pa e.1 * pb e.2 * min (la * pa (w e)) (lb * pb (b e))) ≤
      faces.sum (faceCost pa pb la lb) := by
  classical
  let third (e : A × B) : Sum A B :=
    if (e, Sum.inl (w e)) ∈ faces then Sum.inl (w e) else Sum.inr (b e)
  let pick : (A × B) ↪ ((A × B) × (Sum A B)) :=
    ⟨fun e => (e, third e), fun _ _ h => congrArg Prod.fst h⟩
  have hmap : edges.map pick ⊆ faces := by
    intro f hf
    obtain ⟨e, he, rfl⟩ := Finset.mem_map.mp hf
    change (e, third e) ∈ faces
    by_cases h : (e, Sum.inl (w e)) ∈ faces
    · simpa [third, h] using h
    · simpa [third, h] using (paid e he).resolve_left h
  apply FleetHelpers.ReturnPathPrice.charge_injective edges faces pick _ _ hmap
  · intro e _
    change pa e.1 * pb e.2 * min (la * pa (w e)) (lb * pb (b e)) ≤
      faceCost pa pb la lb (e, third e)
    by_cases h : (e, Sum.inl (w e)) ∈ faces
    · simpa [third, h, faceCost] using
        (mul_le_mul_of_nonneg_left (min_le_left (la * pa (w e)) (lb * pb (b e)))
          (mul_nonneg (hpa e.1) (hpb e.2)))
    · simpa [third, h, faceCost] using
        (mul_le_mul_of_nonneg_left (min_le_right (la * pa (w e)) (lb * pb (b e)))
          (mul_nonneg (hpa e.1) (hpb e.2)))
  · rintro ⟨⟨a, d⟩, t⟩ _
    cases t with
    | inl u => exact mul_nonneg (mul_nonneg (hpa a) (hpb d)) (mul_nonneg hla (hpa u))
    | inr v => exact mul_nonneg (mul_nonneg (hpa a) (hpb d)) (mul_nonneg hlb (hpb v))

end FleetHelpers.ReturnPathMatching
