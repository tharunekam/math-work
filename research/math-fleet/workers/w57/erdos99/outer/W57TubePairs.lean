import W57TubeCount

namespace W57.TubeProjection

/-- Ordered nontrivial chords realized within η of t, of length at most L. -/
noncomputable def pairs (S : Finset ℂ) (t : ℂ) (L η : ℝ) : Finset (ℂ × ℂ) :=
  (S ×ˢ S).filter (fun p => p.1 ≠ p.2 ∧ ‖p.2-p.1‖ ≤ L ∧ ‖(p.2-p.1)-t‖ ≤ η)

/-- Unit separation of the endpoints makes the starting-point map injective
when the displacement tolerance is at most 1/4. -/
theorem pairs_card_le (S : Finset ℂ) (t : ℂ) {D L η : ℝ}
    (hL : 0 ≤ L) (hD : 4*(L+1) ≤ D) (hη : 0 ≤ η) (hη' : η ≤ 1/4)
    (hnorm : ∀ x ∈ S, ‖x‖ = D) (hsep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → 1 ≤ dist x y) :
    ((pairs S t L η).card : ℝ) ≤ 12*D*η+2 := by
  classical
  let P := pairs S t L η
  let X := P.image Prod.fst
  have hsub : X ⊆ S := by
    intro x hx
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hx
    exact (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
  have hinj : Set.InjOn Prod.fst (P : Set (ℂ × ℂ)) := by
    intro p hp q hq hstart
    obtain ⟨hpS,_,_,hpe⟩ := Finset.mem_filter.mp hp
    obtain ⟨hqS,_,_,hqe⟩ := Finset.mem_filter.mp hq
    change p.1 = q.1 at hstart
    apply Prod.ext hstart
    by_contra hne
    have hfar := hsep _ (Finset.mem_product.mp hpS).2 _ (Finset.mem_product.mp hqS).2 hne
    have he : p.2-q.2 = ((p.2-p.1)-t)-((q.2-q.1)-t) := by rw [hstart]; abel
    rw [dist_eq_norm, he] at hfar
    have hnear := norm_sub_le ((p.2-p.1)-t) ((q.2-q.1)-t)
    linarith
  have hcard : X.card = P.card := Finset.card_image_of_injOn hinj
  change (P.card : ℝ) ≤ _
  rw [← hcard]
  apply approximate_starts_card X t hL hD hη hη'
    (fun x hx => hnorm _ (hsub hx)) (fun x hx y hy => hsep _ (hsub hx) _ (hsub hy))
  intro x hx
  obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨hpS,hne,hlen,herr⟩ := Finset.mem_filter.mp hp
  obtain ⟨ha,hb⟩ := Finset.mem_product.mp hpS
  refine ⟨p.2, hnorm _ hb, ?_, hlen, herr⟩
  simpa only [dist_eq_norm] using hsep _ hb _ ha hne.symm

/-- Approximate realizations of all prescribed nonzero or zero steps on a circle. -/
theorem finite_steps_card_le (S H : Finset ℂ) {D L η : ℝ}
    (hL : 0 ≤ L) (hD : 4*(L+1) ≤ D) (hη : 0 ≤ η) (hη' : η ≤ 1/4)
    (hnorm : ∀ x ∈ S, ‖x‖ = D) (hsep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → 1 ≤ dist x y) :
    ((H.biUnion (fun t => pairs S t L η)).card : ℝ) ≤ (H.card : ℝ)*(12*D*η+2) := by
  classical
  have hc : (H.biUnion (fun t => pairs S t L η)).card ≤
      ∑ t ∈ H, (pairs S t L η).card := Finset.card_biUnion_le
  calc
    _ ≤ ∑ t ∈ H, ((pairs S t L η).card : ℝ) := by exact_mod_cast hc
    _ ≤ ∑ _t ∈ H, (12*D*η+2) :=
      Finset.sum_le_sum fun t _ => pairs_card_le S t hL hD hη hη' hnorm hsep
    _ = _ := by simp [nsmul_eq_mul] <;> ring

end W57.TubeProjection

#print axioms W57.TubeProjection.finite_steps_card_le
