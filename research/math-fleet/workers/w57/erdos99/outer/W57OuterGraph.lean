import W57OuterSides
import W57OuterDiameter

/-!
The two facts about the unbounded face reproduce the short adjacent proofs from
SRC/Reduction/Core04.lean, factory-ahmet-demirbas/erdos99-reduction at
6ac62e9246e8433fd5cec887b956282201c992be, adapted from Naveen Stewart,
Erdos99Proof/Core04.lean, d2bab08b0fbd5537310ec2e859107bbc042dd64d.
Apache License, Version 2.0. This file gives a horizontal projection bound for the
actual connected triangle-free unit graph without importing the rest of the
prior structural reduction.
-/
open EstablishedExternalResults Erdos99 Set Metric Complex
open scoped BigOperators Real

noncomputable section
open Classical

namespace W57.OuterDiameter

private lemma isPreconnected_compl_closedBall_zero (R : ℝ) (hR : 0 < R) :
    IsPreconnected (closedBall (0 : ℂ) R)ᶜ := by
  have h := (isPreconnected_ball_diff_singleton (0 : ℂ) R⁻¹).image (fun w : ℂ => w⁻¹)
    (continuousOn_inv₀.mono fun w hw => hw.2)
  convert h using 1
  ext z
  simp only [mem_compl_iff, mem_closedBall, dist_zero_right, not_le, mem_image, mem_diff,
    mem_ball, mem_singleton_iff]
  constructor
  · intro hz
    have hz0 : z ≠ 0 := by rintro rfl; simp at hz; linarith
    refine ⟨z⁻¹, ⟨?_, inv_ne_zero hz0⟩, inv_inv z⟩
    rw [norm_inv]
    exact inv_strictAnti₀ hR hz
  · rintro ⟨w, ⟨hw, hw0⟩, rfl⟩
    rw [norm_inv]
    have hwpos : 0 < ‖w‖ := norm_pos_iff.2 hw0
    calc R = (R⁻¹)⁻¹ := (inv_inv R).symm
      _ < ‖w‖⁻¹ := inv_strictAnti₀ hwpos hw

private theorem ncard_faces_eq {V : Finset ℂ} {E : Finset (Sym2 ℂ)} (hfin : (faces V E).Finite) :
    (faces V E).ncard = (boundedFaces V E).ncard + 1 := by
  have hc : IsCompact (drawing V E) := by
    refine V.finite_toSet.isCompact.union (E.finite_toSet.isCompact_biUnion fun e _ => ?_)
    induction e using Sym2.ind with
    | _ a b => rw [edgeSeg_mk, segment_eq_image]; exact isCompact_Icc.image (by fun_prop)
  obtain ⟨R0, hR0⟩ := hc.isBounded.subset_closedBall (0 : ℂ)
  set R := max R0 1 with hRdef
  have hR : 0 < R := lt_of_lt_of_le one_pos (le_max_right _ _)
  set U := (closedBall (0 : ℂ) R)ᶜ with hUdef
  have hUD : U ⊆ (drawing V E)ᶜ := fun z hz hzD =>
    hz (closedBall_subset_closedBall (le_max_left _ _) (hR0 hzD))
  have hUc : IsPreconnected U := isPreconnected_compl_closedBall_zero R hR
  set p : ℂ := ((2 * R : ℝ) : ℂ) with hpdef
  have hpU : p ∈ U := by
    simp only [hUdef, mem_compl_iff, mem_closedBall, dist_zero_right, not_le, hpdef,
      Complex.norm_real, Real.norm_eq_abs]
    rw [abs_of_pos (by linarith)]; linarith
  set f0 := connectedComponentIn (drawing V E)ᶜ p with hf0def
  have hf0 : f0 ∈ faces V E := mem_faces_iff.2 ⟨p, hUD hpU, rfl⟩
  have hUf0 : U ⊆ f0 := hUc.subset_connectedComponentIn hpU hUD
  have hf0unb : ¬ Bornology.IsBounded f0 := by
    intro hb
    obtain ⟨r, hr⟩ := hb.subset_closedBall (0 : ℂ)
    set q : ℂ := ((max r R + 1 : ℝ) : ℂ)
    have hqU : q ∈ U := by
      simp only [hUdef, mem_compl_iff, mem_closedBall, dist_zero_right, not_le, q,
        Complex.norm_real, Real.norm_eq_abs]
      rw [abs_of_pos (by linarith [le_max_right r R])]; linarith [le_max_right r R]
    have := hr (hUf0 hqU)
    simp only [mem_closedBall, dist_zero_right, q, Complex.norm_real, Real.norm_eq_abs] at this
    rw [abs_of_pos (by linarith [le_max_right r R])] at this
    linarith [le_max_left r R]
  have hunb : ∀ f ∈ faces V E, ¬ Bornology.IsBounded f → f = f0 := by
    intro f hf hfb
    have : ¬ f ⊆ closedBall (0 : ℂ) R := fun h => hfb (isBounded_closedBall.subset h)
    obtain ⟨z, hzf, hzR⟩ := Set.not_subset.1 this
    obtain ⟨x, -, rfl⟩ := mem_faces_iff.1 hf
    rw [connectedComponentIn_eq hzf]
    exact (connectedComponentIn_eq (hUf0 hzR)).symm
  have heq : faces V E = insert f0 (boundedFaces V E) := by
    ext f
    simp only [mem_insert_iff, boundedFaces, mem_setOf_eq]
    constructor
    · intro hf
      by_cases hb : Bornology.IsBounded f
      · exact Or.inr ⟨hf, hb⟩
      · exact Or.inl (hunb f hf hb)
    · rintro (rfl | ⟨hf, -⟩)
      · exact hf0
      · exact hf
  rw [heq, Set.ncard_insert_of_notMem (fun h => hf0unb h.2)
    (hfin.subset fun f hf => hf.1)]


private def lo (e : Sym2 ℂ) : ℝ :=
  Sym2.lift ⟨fun a b : ℂ => min a.re b.re, fun a b => min_comm _ _⟩ e

private def hi (e : Sym2 ℂ) : ℝ :=
  Sym2.lift ⟨fun a b : ℂ => max a.re b.re, fun a b => max_comm _ _⟩ e

private theorem marked_at_extremum {V : Finset ℂ} {E : Finset (Sym2 ℂ)}
    (hP : IsPlaneGraph V E) {z dir : ℂ} (hz : z ∈ drawing V E)
    (hgen : ∀ v ∈ V, v.re ≠ z.re)
    (hray : ∀ t : ℝ, 0 < t → z + (t : ℂ) * dir ∉ drawing V E) :
    ∃ e ∈ E.filter (fun e => Visible V E e dir), z.re ∈ Icc (lo e) (hi e) := by
  rcases hz with hzV | hzE
  · exact ((hgen z hzV) rfl).elim
  obtain ⟨e, he, hseg⟩ := mem_iUnion₂.mp hzE
  induction e using Sym2.ind with
  | _ a b =>
    have ha := hgen a (hP.mem_V _ he a (by simp))
    have hb := hgen b (hP.mem_V _ he b (by simp))
    have hopen : z ∈ openSegment ℝ a b := mem_openSegment_of_ne_left_right
      (fun h => ha (congrArg Complex.re h)) (fun h => hb (congrArg Complex.re h)) hseg
    let L : ℂ →ᵃ[ℝ] ℝ := Complex.reCLM.toLinearMap.toAffineMap
    have hh := mem_image_of_mem L (show z ∈ segment ℝ a b from hseg)
    rw [image_segment, segment_eq_uIcc] at hh
    change z.re ∈ Icc (min a.re b.re) (max a.re b.re) at hh
    have hnv : a.re ≠ b.re := by
      intro hab
      rw [hab, min_self, max_self] at hh
      exact ha (hab.trans (le_antisymm hh.1 hh.2))
    exact ⟨s(a, b), Finset.mem_filter.mpr ⟨he, hnv, z, hopen, hray⟩, hh⟩

/-- The connected unit drawing has at least its horizontal span in top-visible
edges and separately in bottom-visible edges. Vertical bridges need no credit. -/
theorem width_le_visible_counts {V : Finset ℂ} {E : Finset (Sym2 ℂ)}
    (hP : IsPlaneGraph V E) (hG : GraphConnected V E)
    (hedge : ∀ a b, s(a, b) ∈ E → dist a b ≤ 1) {p q : ℂ} (hp : p ∈ V) (hq : q ∈ V) :
    q.re - p.re ≤ (E.filter (fun e => Visible V E e I)).card ∧
    q.re - p.re ≤ (E.filter (fun e => Visible V E e (-I))).card := by
  let exc := V.image Complex.re
  have span (e : Sym2 ℂ) (he : e ∈ E) : hi e - lo e ≤ 1 := by
    induction e using Sym2.ind with
    | _ a b =>
      have hh : |a.re - b.re| ≤ 1 := (abs_re_le_norm (a-b)).trans (by
        simpa only [dist_eq_norm] using hedge a b he)
      change max a.re b.re - min a.re b.re ≤ 1
      rcases le_total a.re b.re with h | h
      · rw [max_eq_right h, min_eq_left h]
        linarith [(abs_le.mp hh).1]
      · rw [max_eq_left h, min_eq_right h]
        exact (abs_le.mp hh).2
  have covered {t : ℝ} (ht : t ∈ Ioo p.re q.re) (hn : t ∉ exc) :
      (∃ e ∈ E.filter (fun e => Visible V E e I), t ∈ Icc (lo e) (hi e)) ∧
      (∃ e ∈ E.filter (fun e => Visible V E e (-I)), t ∈ Icc (lo e) (hi e)) := by
    have link (a b : ℂ) (he : s(a,b) ∈ E) :
        ∃ C ⊆ drawing V E, IsPreconnected C ∧ a ∈ C ∧ b ∈ C := by
      refine ⟨segment ℝ a b, fun z hz => Or.inr (mem_iUnion₂.mpr ⟨s(a,b),he,hz⟩),
        (convex_segment a b).isPreconnected, left_mem_segment ℝ a b, right_mem_segment ℝ a b⟩
    obtain ⟨u, hu, hut, l, hl, hlt, bounds⟩ := slice_extrema_of_reachable
      (isCompact_drawing V E) (fun a b => s(a,b) ∈ E) link Complex.re Complex.im
      Complex.continuous_re Complex.continuous_im (Or.inl hp) (hG.2 p hp q hq)
      (show t ∈ Icc p.re q.re from ⟨ht.1.le, ht.2.le⟩)
    have generic {z : ℂ} (hzt : z.re = t) (v : ℂ) (hv : v ∈ V) : v.re ≠ z.re :=
      fun h => hn (Finset.mem_image.mpr ⟨v,hv,h.trans hzt⟩)
    constructor
    · rw [← hut]
      apply marked_at_extremum hP hu (generic hut)
      intro r hr hm
      have hh := (bounds (u + (r : ℂ) * I) hm (by simpa using hut)).2
      simp at hh
      linarith
    · rw [← hlt]
      apply marked_at_extremum hP hl (generic hlt)
      intro r hr hm
      have hh := (bounds (l + (r : ℂ) * (-I)) hm (by simpa using hlt)).1
      simp at hh
      linarith
  constructor
  · apply width_le_card_of_cover _ lo hi exc p.re q.re
      (fun e he => span e (Finset.mem_filter.mp he).1)
    intro t ht
    by_cases hn : t ∈ exc
    · exact Or.inl hn
    · obtain ⟨e,he,ht'⟩ := (covered ht hn).1
      exact Or.inr (mem_iUnion₂.mpr ⟨e,he,ht'⟩)
  · apply width_le_card_of_cover _ lo hi exc p.re q.re
      (fun e he => span e (Finset.mem_filter.mp he).1)
    intro t ht
    by_cases hn : t ∈ exc
    · exact Or.inl hn
    · obtain ⟨e,he,ht'⟩ := (covered ht hn).2
      exact Or.inr (mem_iUnion₂.mpr ⟨e,he,ht'⟩)

/-- A connected triangle-free unit graph on a separated complex point set has
at most twice its order minus two minus the projected distance of any pair. -/
theorem edge_bound_unit_horizontal (V : Finset ℂ)
    (hsep : ∀ x ∈ V, ∀ y ∈ V, x ≠ y → 1 ≤ dist x y)
    (htri : ∀ x ∈ V, ∀ y ∈ V, ∀ z ∈ V, dist x y = 1 → dist y z = 1 → dist z x ≠ 1)
    (hG : GraphConnected V (unitPairs V)) {p q : ℂ} (hp : p ∈ V) (hq : q ∈ V) :
    ((unitPairs V).card : ℝ) ≤ 2 * V.card - 2 - (q.re - p.re) := by
  let E := unitPairs V
  have hP := isPlaneGraph_unitPairs hsep
  obtain ⟨hfin, heul⟩ := euler_formula hP hG
  have hbf : (boundedFaces V E).Finite := hfin.subset fun f hf => hf.1
  let B := hbf.toFinset
  have hB (f : Set ℂ) (hf : f ∈ B) : f ∈ faces V E ∧ Bornology.IsBounded f :=
    hbf.mem_toFinset.mp hf
  have hc : B.card = (boundedFaces V E).ncard := by
    have heq : (B : Set (Set ℂ)) = boundedFaces V E := hbf.coe_toFinset
    simpa using congrArg Set.ncard heq
  have euler : V.card + B.card = E.card + 1 := by
    have hh := ncard_faces_eq (V := V) (E := E) hfin
    change V.card + (faces V E).ncard = E.card + 2 at heul
    omega
  have degree (f : Set ℂ) (hf : f ∈ B) : 4 ≤ (E.filter fun e => e ∈ bdryEdges E f).card := by
    have hsub : bdryEdges E f ⊆ E := Finset.filter_subset _ _
    have heq : (E.filter fun e => e ∈ bdryEdges E f) = bdryEdges E f := by
      ext e
      simp only [Finset.mem_filter]
      exact ⟨And.right, fun h => ⟨hsub h,h⟩⟩
    rw [heq]
    exact (cycle_of_not_forest hsub htri
      (not_forest_bdryEdges_of_bounded hP (hB f hf).1 (hB f hf).2)).1
  obtain ⟨hU,hL⟩ := width_le_visible_counts hP hG
    (fun a b h => (mem_unitPairs.mp h).2.2.le) hp hq
  apply edge_bound_of_side_budget E B (fun e f => e ∈ bdryEdges E f)
    (E.filter fun e => Visible V E e I) (E.filter fun e => Visible V E e (-I)) V.card
    (q.re-p.re) (Finset.filter_subset _ _) (Finset.filter_subset _ _) euler degree _ hU hL
  intro e he
  simpa only [Finset.mem_filter, he, true_and] using bounded_faces_visible_budget hP B hB he


/-- A rigid motion preserves the number of unit edges. -/
private theorem card_unitPairs_isometric_image (V : Finset ℂ) (f : ℂ → ℂ) (hf : Isometry f) :
    (unitPairs (V.image f)).card = (unitPairs V).card := by
  have heq : unitPairs (V.image f) = (unitPairs V).image (Sym2.map f) := by
    ext e
    constructor
    · induction e using Sym2.ind with
      | _ a b =>
        intro h
        obtain ⟨ha, hb, hab⟩ := mem_unitPairs.mp h
        obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp ha
        obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hb
        exact Finset.mem_image.mpr ⟨s(x,y), mem_unitPairs.mpr ⟨hx,hy,by rwa [hf.dist_eq] at hab⟩,rfl⟩
    · intro h
      obtain ⟨e',he',rfl⟩ := Finset.mem_image.mp h
      induction e' using Sym2.ind with
      | _ x y =>
        obtain ⟨hx,hy,hxy⟩ := mem_unitPairs.mp he'
        exact mem_unitPairs.mpr ⟨Finset.mem_image_of_mem _ hx, Finset.mem_image_of_mem _ hy,
          (hf.dist_eq _ _).trans hxy⟩
  rw [heq, Finset.card_image_of_injective _ (Sym2.map.injective hf.injective)]

/-- In a connected triangle-free unit graph on a separated set, the edge
deficit from twice the number of vertices minus two dominates every chord. -/
theorem edge_bound_unit_distance (V : Finset ℂ)
    (hsep : ∀ x ∈ V, ∀ y ∈ V, x ≠ y → 1 ≤ dist x y)
    (htri : ∀ x ∈ V, ∀ y ∈ V, ∀ z ∈ V, dist x y = 1 → dist y z = 1 → dist z x ≠ 1)
    (hG : GraphConnected V (unitPairs V)) {p q : ℂ} (hp : p ∈ V) (hq : q ∈ V) :
    ((unitPairs V).card : ℝ) ≤ 2 * V.card - 2 - dist p q := by
  by_cases hpq : p = q
  · subst q
    simpa using edge_bound_unit_horizontal V hsep htri hG hp hp
  let w := q - p
  have hw : w ≠ 0 := sub_ne_zero.mpr (fun h => hpq h.symm)
  have hn : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hw
  let f : ℂ → ℂ := fun z => ((z-p)/w) * (‖w‖ : ℂ)
  have hf : Isometry f := Isometry.of_dist_eq (by
    intro a b
    have hd : f a - f b = ((a-b)/w) * (‖w‖ : ℂ) := by
      simp only [f,div_eq_mul_inv]
      ring
    rw [dist_eq_norm,hd,norm_mul,norm_div,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (norm_nonneg _),div_mul_cancel₀ _ hn,dist_eq_norm])
  let W := V.image f
  have hs : ∀ x ∈ W, ∀ y ∈ W, x ≠ y → 1 ≤ dist x y := by
    intro a ha b hb hab
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hb
    rw [hf.dist_eq]
    exact hsep x hx y hy (fun h => hab (congrArg f h))
  have hnt : ∀ x ∈ W, ∀ y ∈ W, ∀ z ∈ W, dist x y = 1 → dist y z = 1 → dist z x ≠ 1 := by
    intro a ha b hb c hc
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hc
    simpa only [hf.dist_eq] using htri x hx y hy z hz
  have hconn : GraphConnected W (unitPairs W) := by
    refine ⟨hG.1.image f, ?_⟩
    intro a ha b hb
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hb
    apply (hG.2 x hx y hy).lift f
    intro u v huv
    obtain ⟨hu,hv,hd⟩ := mem_unitPairs.mp huv
    exact mem_unitPairs.mpr ⟨Finset.mem_image_of_mem _ hu, Finset.mem_image_of_mem _ hv,
      (hf.dist_eq _ _).trans hd⟩
  have hp0 : f p = 0 := by simp [f]
  have hq0 : f q = (‖w‖ : ℂ) := by change (w / w) * _ = _; rw [div_self hw,one_mul]
  have hspan : (f q).re - (f p).re = dist p q := by
    rw [hp0,hq0,Complex.zero_re,Complex.ofReal_re,sub_zero,dist_comm,dist_eq_norm]
  have hcard : W.card = V.card := Finset.card_image_of_injective _ hf.injective
  have hecard : (unitPairs W).card = (unitPairs V).card := card_unitPairs_isometric_image V f hf
  have bound := edge_bound_unit_horizontal W hs hnt hconn
    (Finset.mem_image_of_mem f hp) (Finset.mem_image_of_mem f hq)
  rwa [hspan,hcard,hecard] at bound

end W57.OuterDiameter

#print axioms W57.OuterDiameter.width_le_visible_counts
#print axioms W57.OuterDiameter.edge_bound_unit_horizontal
#print axioms W57.OuterDiameter.edge_bound_unit_distance
