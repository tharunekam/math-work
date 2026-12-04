import OMAStatements.S_erdos_132

namespace Erdos132.CollinearRare
open Finset
open scoped Classical
open OMA.S_erdos_132 (pairMultiplicity rareDistances)

abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- A coordinate on a finite collinear set, in the distance units of the plane. -/
theorem line_coordinate (A : Finset Plane) (hc : Collinear ℝ (A : Set Plane)) :
    ∃ f : Plane → ℝ, ∀ x ∈ A, ∀ y ∈ A, dist x y = |f x - f y| := by
  classical
  obtain ⟨o, v, hv⟩ := (collinear_iff_exists_forall_eq_smul_vadd _).mp hc
  let r (x : Plane) : ℝ := if hx : x ∈ A then (hv x hx).choose else 0
  have hr (x : Plane) (hx : x ∈ A) : x = r x • v +ᵥ o := by
    simpa [r, hx] using (hv x hx).choose_spec
  refine ⟨fun x => r x * ‖v‖, ?_⟩
  intro x hx y hy
  calc
    dist x y = dist (r x • v +ᵥ o) (r y • v +ᵥ o) := congrArg₂ dist (hr x hx) (hr y hy)
    _ = |r x - r y| * ‖v‖ := by
      rw [dist_vadd_cancel_right, dist_eq_norm, ← sub_smul, norm_smul, Real.norm_eq_abs]
    _ = |r x * ‖v‖ - r y * ‖v‖| := by rw [← sub_mul, abs_mul, abs_of_nonneg (norm_nonneg _)]

private theorem coordinate_injective {A : Finset Plane} {f : Plane → ℝ}
    (hf : ∀ x ∈ A, ∀ y ∈ A, dist x y = |f x - f y|) :
    Set.InjOn f (A : Set Plane) := by
  intro a ha b hb he
  apply dist_eq_zero.mp
  simp [hf a ha b hb, he]

/-- For fixed positive distance, code each ordered pair by its left endpoint and
its orientation. The largest point never occurs as a left endpoint. -/
theorem ordered_edges_le_twice_pred (A : Finset Plane) (hc : Collinear ℝ (A : Set Plane))
    (d : ℝ) : (A.offDiag.filter (fun p => dist p.1 p.2 = d)).card ≤ 2 * (A.card - 1) := by
  classical
  obtain hA | hA := A.eq_empty_or_nonempty
  · simp [hA]
  obtain ⟨f, hf⟩ := line_coordinate A hc
  have hfInj := coordinate_injective hf
  obtain ⟨m, hm, hmax⟩ := A.exists_max_image f hA
  let F := A.offDiag.filter (fun p => dist p.1 p.2 = d)
  let T := (A.erase m) ×ˢ (Finset.univ : Finset Bool)
  let code (p : Plane × Plane) : Plane × Bool :=
    if f p.1 < f p.2 then (p.1, true) else (p.2, false)
  have data {a b : Plane} (h : (a,b) ∈ F) :
      a ∈ A ∧ b ∈ A ∧ f a ≠ f b ∧ |f a - f b| = d := by
    obtain ⟨hab, hd⟩ := mem_filter.mp h
    obtain ⟨ha, hb, hne⟩ := mem_offDiag.mp hab
    exact ⟨ha, hb, fun he => hne (hfInj ha hb he), (hf a ha b hb).symm.trans hd⟩
  have hcard : F.card ≤ T.card := by
    apply Finset.card_le_card_of_injOn code
    · rintro ⟨a,b⟩ hab
      obtain ⟨ha, hb, hne, _⟩ := data hab
      by_cases h : f a < f b
      · have hm' : a ≠ m := by
          rintro rfl
          exact (not_lt_of_ge (hmax b hb)) h
        simpa [T, code, h] using (And.intro ha hm')
      · have hm' : b ≠ m := by
          rintro rfl
          exact h (lt_of_le_of_ne (hmax a ha) hne)
        simpa [T, code, h] using (And.intro hb hm')
    · rintro ⟨a,b⟩ hab ⟨u,v⟩ huv he
      obtain ⟨ha, hb, hne, hd⟩ := data hab
      obtain ⟨hu, hv, hne', hd'⟩ := data huv
      by_cases h : f a < f b <;> by_cases h' : f u < f v <;> simp [code, h, h'] at he
      · subst u
        rw [abs_of_nonpos (sub_nonpos.mpr h.le)] at hd
        rw [abs_of_nonpos (sub_nonpos.mpr h'.le)] at hd'
        exact Prod.ext rfl (hfInj hb hv (by linarith))
      · subst v
        rw [abs_of_nonneg (sub_nonneg.mpr (le_of_not_gt h))] at hd
        rw [abs_of_nonneg (sub_nonneg.mpr (le_of_not_gt h'))] at hd'
        exact Prod.ext (hfInj ha hu (by linarith)) rfl
  have ht : T.card = (A.card - 1) * 2 := by simp [T, card_erase_of_mem hm]
  change F.card ≤ _
  omega

theorem multiplicity_le_pred (A : Finset Plane) (hc : Collinear ℝ (A : Set Plane))
    (d : ℝ) : pairMultiplicity A d ≤ A.card - 1 := by
  exact Nat.div_le_of_le_mul (ordered_edges_le_twice_pred A hc d)

private theorem realized_pos {A : Finset Plane} {d : ℝ}
    (h : d ∈ A.offDiag.image (fun p => dist p.1 p.2)) : 1 ≤ pairMultiplicity A d := by
  classical
  obtain ⟨⟨a,b⟩, hab, hd⟩ := mem_image.mp h
  obtain ⟨ha,hb,hne⟩ := mem_offDiag.mp hab
  let F := A.offDiag.filter (fun p => dist p.1 p.2 = d)
  have htwo : 1 < F.card := by
    apply Finset.one_lt_card.mpr
    exact ⟨(a,b), mem_filter.mpr ⟨hab,hd⟩, (b,a),
      mem_filter.mpr ⟨mem_offDiag.mpr ⟨hb,ha,hne.symm⟩, (dist_comm b a).trans hd⟩,
      fun he => hne (congrArg Prod.fst he)⟩
  change 1 ≤ F.card / 2
  omega

theorem rare_eq_realized (A : Finset Plane) (hc : Collinear ℝ (A : Set Plane)) :
    rareDistances A = A.offDiag.image (fun p => dist p.1 p.2) := by
  classical
  apply Finset.Subset.antisymm (Finset.filter_subset _ _)
  intro d hd
  exact mem_filter.mpr ⟨hd, realized_pos hd, (multiplicity_le_pred A hc d).trans (Nat.sub_le _ _)⟩

/-- Distances from a least point distinguish all other points. -/
theorem pred_card_le_rare (A : Finset Plane) (hc : Collinear ℝ (A : Set Plane)) :
    A.card - 1 ≤ (rareDistances A).card := by
  classical
  obtain hA | hA := A.eq_empty_or_nonempty
  · simp [hA]
  obtain ⟨f, hf⟩ := line_coordinate A hc
  obtain ⟨m, hm, hmin⟩ := A.exists_min_image f hA
  rw [rare_eq_realized A hc, ← card_erase_of_mem hm]
  apply Finset.card_le_card_of_injOn (fun a => dist m a)
  · intro a ha
    obtain ⟨ham, ha'⟩ := mem_erase.mp ha
    exact mem_image.mpr ⟨(m,a), mem_offDiag.mpr ⟨hm,ha',ham.symm⟩,rfl⟩
  · intro a ha b hb he
    have ha' := (mem_erase.mp ha).2
    have hb' := (mem_erase.mp hb).2
    change dist m a = dist m b at he
    rw [hf m hm a ha', hf m hm b hb', abs_of_nonpos (sub_nonpos.mpr (hmin a ha')),
      abs_of_nonpos (sub_nonpos.mpr (hmin b hb'))] at he
    exact coordinate_injective hf ha' hb' (by linarith)

end Erdos132.CollinearRare

#print axioms Erdos132.CollinearRare.line_coordinate
#print axioms Erdos132.CollinearRare.ordered_edges_le_twice_pred
#print axioms Erdos132.CollinearRare.multiplicity_le_pred
#print axioms Erdos132.CollinearRare.rare_eq_realized
#print axioms Erdos132.CollinearRare.pred_card_le_rare
