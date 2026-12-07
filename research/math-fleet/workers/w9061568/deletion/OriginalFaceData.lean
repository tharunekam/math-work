import ProjectiveFaceDeficit

/-!
# Projective face identities for the original finite point set

The moment-curve dualization and line/vertex bijection in the proof are from
`proofs/Erdos101.erdos_101.R22.H1.lean`, upstream commit
`def3976f019e278b2142b7f9f83e6916f1589aff`, lines 1890–1905 and 1927–2053.
The new conclusion identifies the face deficit, the chamber count and the
pair count simultaneously for that concrete dual arrangement.
-/

namespace OMA.P_Erdos101_erdos_101_R22_H1.OriginalFaceData
open OMA.P_Erdos101_erdos_101_R22_H1
open EuclideanGeometry ProjectiveFaceCount ProjectiveLineEdges ProjectiveFaceDeficit
noncomputable section
open scoped Classical Finset BigOperators EuclideanGeometry

theorem original_face_identities (S : Finset ℝ²) (hn : 14 ≤ S.card)
    (hfive : NonCollinearFor 5 (S : Set ℝ²)) :
    ∃ (t : ℝ) (A : Finset Line) (m : Line), A = S.image (dualLine t) ∧ m ∈ A ∧
      A.card = S.card ∧ (∀ k : ℕ, 2 ≤ k → vertexCount A k = (linesWithPointsFor k (S : Set ℝ²)).ncard) ∧
      (∀ l ∈ A, 5 ≤ (marks A l).card) ∧
      faceDeficit A m + (linesWithPointsFor 4 (S : Set ℝ²)).ncard + 3 =
        (linesWithPointsFor 2 (S : Set ℝ²)).ncard ∧
      (representatives A m).card = 4 * (linesWithPointsFor 4 (S : Set ℝ²)).ncard +
        faceDeficit A m + 2 * (linesWithPointsFor 3 (S : Set ℝ²)).ncard + 4 ∧
      S.card * (S.card - 1) = 14 * (linesWithPointsFor 4 (S : Set ℝ²)).ncard +
        2 * faceDeficit A m + 6 * (linesWithPointsFor 3 (S : Set ℝ²)).ncard + 6 := by
  obtain ⟨t, hnz_t, hnp_t⟩ := exists_good_dual_param S
  set 𝒜 : Finset Line := S.image (dualLine t)
  have hinj_dual : Set.InjOn (dualLine t) (S : Set ℝ²) := by
    intro p hp q hq heq
    by_contra hne
    have hc := hnp_t p hp q hq hne
    rw [heq] at hc
    exact hc (by simp only [crossL]; ring)
  have h𝒜_card : 𝒜.card = S.card := Finset.card_image_of_injOn hinj_dual
  have hnz : ∀ m ∈ 𝒜, m.1 ≠ 0 ∨ m.2.1 ≠ 0 := by
    intro m hm; obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hm; exact hnz_t p hp
  have hnp : ∀ m1 ∈ 𝒜, ∀ m2 ∈ 𝒜, m1 ≠ m2 → crossL m1 m2 ≠ 0 := by
    intro m1 hm1 m2 hm2 hne
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hm1
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hm2
    exact hnp_t p hp q hq (fun h => hne (by rw [h]))
  let Sv : (ℝ × ℝ) → Finset ℝ² := fun v => S.filter (fun r => evalL (dualLine t r) v = 0)
  let lineOfV : (ℝ × ℝ) → AffineSubspace ℝ ℝ² := fun v => affineSpan ℝ (Sv v : Set ℝ²)
  have hmult_eq_Sv : ∀ v : ℝ × ℝ, mult 𝒜 v = (Sv v).card := by
    intro v
    symm
    refine Finset.card_bij (fun r _ => dualLine t r) ?_ ?_ ?_
    · intro r hr
      exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_filter.mp hr).1, (Finset.mem_filter.mp hr).2⟩
    · intro r1 hr1 r2 hr2 heq
      exact hinj_dual (Finset.mem_filter.mp hr1).1 (Finset.mem_filter.mp hr2).1 heq
    · intro m hm
      obtain ⟨r, hrS, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hm).1
      exact ⟨r, Finset.mem_filter.mpr ⟨hrS, (Finset.mem_filter.mp hm).2⟩, rfl⟩
  have hSv_inter : ∀ p ∈ S, ∀ q ∈ S, p ≠ q →
      Sv (interL (dualLine t p) (dualLine t q)) = S.filter (fun r => r ∈ line[ℝ, p, q]) := by
    intro p hp q hq hpq
    ext r
    simp only [Sv, Finset.mem_filter]
    constructor
    · rintro ⟨hrS, hev⟩
      refine ⟨hrS, (mem_line_iff_det_zero hpq).mpr ?_⟩
      rw [evalL_interL_dualLine t p q r (hnp_t p hp q hq hpq), div_eq_zero_iff] at hev
      exact hev.resolve_right (hnp_t p hp q hq hpq)
    · rintro ⟨hrS, hrL⟩
      refine ⟨hrS, ?_⟩
      rw [evalL_interL_dualLine t p q r (hnp_t p hp q hq hpq), (mem_line_iff_det_zero hpq).mp hrL, zero_div]
  have hlineOfV_inter : ∀ p ∈ S, ∀ q ∈ S, p ≠ q →
      lineOfV (interL (dualLine t p) (dualLine t q)) = line[ℝ, p, q] := by
    intro p hp q hq hpq
    simp only [lineOfV, hSv_inter p hp q hq hpq]
    apply le_antisymm
    · exact affineSpan_le.mpr (fun r hr => (Finset.mem_filter.mp (Finset.mem_coe.mp hr)).2)
    · refine affineSpan_le.mpr (Set.pair_subset ?_ ?_)
      · exact subset_affineSpan ℝ _ (Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hp, left_mem_affineSpan_pair ℝ p q⟩))
      · exact subset_affineSpan ℝ _ (Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hq, right_mem_affineSpan_pair ℝ p q⟩))
  -- Every vertex v ∈ verts 𝒜 has 2 ≤ mult 𝒜 v ≤ 4
  have hmult_bounds : ∀ v ∈ verts 𝒜, 2 ≤ mult 𝒜 v ∧ mult 𝒜 v ≤ 4 := by
    intro v hv
    obtain ⟨⟨m1, m2⟩, hm, rfl⟩ := Finset.mem_image.mp hv
    have hm' := Finset.mem_offDiag.mp hm
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hm'.1
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hm'.2.1
    have hpq : p ≠ q := fun h => hm'.2.2 (by rw [h])
    rw [hmult_eq_Sv, hSv_inter p hp q hq hpq]
    constructor
    · have hsub2 : ({p, q} : Finset ℝ²) ⊆ S.filter (fun r => r ∈ line[ℝ, p, q]) := by
        intro r hr; simp only [Finset.mem_insert, Finset.mem_singleton] at hr
        rcases hr with hr1 | hr2
        · rw [hr1]; exact Finset.mem_filter.mpr ⟨hp, left_mem_affineSpan_pair ℝ p q⟩
        · rw [hr2]; exact Finset.mem_filter.mpr ⟨hq, right_mem_affineSpan_pair ℝ p q⟩
      have h2 := Finset.card_le_card hsub2
      rw [Finset.card_pair hpq] at h2
      exact h2
    · by_contra hgt
      have hge5 : 5 ≤ (S.filter (fun r => r ∈ line[ℝ, p, q])).card := by omega
      obtain ⟨T5, hT5sub, hT5card⟩ := Finset.exists_subset_card_eq hge5
      have hT5S : (T5 : Set ℝ²) ⊆ (S : Set ℝ²) := fun r hr => Finset.mem_coe.mpr (Finset.mem_filter.mp (hT5sub hr)).1
      have hT5col : Collinear ℝ (T5 : Set ℝ²) := by
        rw [collinear_iff_exists_forall_eq_smul_vadd]
        refine ⟨p, q - p, fun r hr => ?_⟩
        have hrL := (Finset.mem_filter.mp (hT5sub (Finset.mem_coe.mp hr))).2
        obtain ⟨s, hs⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hrL
        refine ⟨s, ?_⟩
        rw [← hs, AffineMap.lineMap_apply_module]
        ext i; simp only [vadd_eq_add, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
      exact hfive (T5 : Set ℝ²) hT5S T5.finite_toSet (by rw [Set.ncard_coe_finset, hT5card]) hT5col
  -- For any k, ((verts 𝒜).filter (fun v => mult 𝒜 v = k)).card = (linesWithPointsFor k (S : Set ℝ²)).ncard
  have hncard_eq : ∀ k : ℕ, 2 ≤ k →
      ((verts 𝒜).filter (fun v => mult 𝒜 v = k)).card = (linesWithPointsFor k (S : Set ℝ²)).ncard := by
    intro k hk
    set Vk := (verts 𝒜).filter (fun v => mult 𝒜 v = k)
    have himg : ((Vk.image lineOfV : Finset (AffineSubspace ℝ ℝ²)) : Set (AffineSubspace ℝ ℝ²)) =
        linesWithPointsFor k (S : Set ℝ²) := by
      ext L
      rw [Finset.mem_coe, Finset.mem_image]
      constructor
      · rintro ⟨v, hv, rfl⟩
        have hvV := (Finset.mem_filter.mp hv).1
        have hvm := (Finset.mem_filter.mp hv).2
        obtain ⟨⟨m1, m2⟩, hm, rfl⟩ := Finset.mem_image.mp hvV
        have hm' := Finset.mem_offDiag.mp hm
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hm'.1
        obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hm'.2.1
        have hpq : p ≠ q := fun h => hm'.2.2 (by rw [h])
        rw [hlineOfV_inter p hp q hq hpq]
        refine ⟨⟨p, Finset.mem_coe.mpr hp, q, Finset.mem_coe.mpr hq, hpq, rfl⟩, ?_⟩
        have hset_eq : (line[ℝ, p, q] : Set ℝ²) ∩ (S : Set ℝ²) = ((S.filter (fun r => r ∈ line[ℝ, p, q]) : Finset ℝ²) : Set ℝ²) := by
          ext r; simp only [Set.mem_inter_iff, SetLike.mem_coe, Finset.mem_filter]; tauto
        rw [hset_eq, Set.ncard_coe_finset, ← hSv_inter p hp q hq hpq, ← hmult_eq_Sv, hvm]
      · rintro ⟨⟨p, hp, q, hq, hpq, rfl⟩, hncard⟩
        have hpS : p ∈ S := Finset.mem_coe.mp hp
        have hqS : q ∈ S := Finset.mem_coe.mp hq
        set v := interL (dualLine t p) (dualLine t q)
        have hne_dual : dualLine t p ≠ dualLine t q := fun h => hpq (hinj_dual hpS hqS h)
        have hvV : v ∈ verts 𝒜 := Finset.mem_image.mpr
          ⟨(dualLine t p, dualLine t q), Finset.mem_offDiag.mpr
            ⟨Finset.mem_image_of_mem _ hpS, Finset.mem_image_of_mem _ hqS, hne_dual⟩, rfl⟩
        have hvm : mult 𝒜 v = k := by
          rw [hmult_eq_Sv, hSv_inter p hpS q hqS hpq]
          have hset_eq : (line[ℝ, p, q] : Set ℝ²) ∩ (S : Set ℝ²) = ((S.filter (fun r => r ∈ line[ℝ, p, q]) : Finset ℝ²) : Set ℝ²) := by
            ext r; simp only [Set.mem_inter_iff, SetLike.mem_coe, Finset.mem_filter]; tauto
          rw [hset_eq, Set.ncard_coe_finset] at hncard
          exact hncard
        exact ⟨v, Finset.mem_filter.mpr ⟨hvV, hvm⟩, hlineOfV_inter p hpS q hqS hpq⟩
    have hinj_L : Set.InjOn lineOfV (Vk : Set (ℝ × ℝ)) := by
      intro v1 hv1 v2 hv2 heq
      have hv1V := (Finset.mem_filter.mp hv1).1
      have hv2V := (Finset.mem_filter.mp hv2).1
      obtain ⟨⟨m1, m2⟩, hm1, rfl⟩ := Finset.mem_image.mp hv1V
      have hm1' := Finset.mem_offDiag.mp hm1
      obtain ⟨p1, hp1, rfl⟩ := Finset.mem_image.mp hm1'.1
      obtain ⟨q1, hq1, rfl⟩ := Finset.mem_image.mp hm1'.2.1
      have hpq1 : p1 ≠ q1 := fun h => hm1'.2.2 (by rw [h])
      obtain ⟨⟨n1, n2⟩, hm2, rfl⟩ := Finset.mem_image.mp hv2V
      have hm2' := Finset.mem_offDiag.mp hm2
      obtain ⟨p2, hp2, rfl⟩ := Finset.mem_image.mp hm2'.1
      obtain ⟨q2, hq2, rfl⟩ := Finset.mem_image.mp hm2'.2.1
      have hpq2 : p2 ≠ q2 := fun h => hm2'.2.2 (by rw [h])
      rw [hlineOfV_inter p1 hp1 q1 hq1 hpq1, hlineOfV_inter p2 hp2 q2 hq2 hpq2] at heq
      have hp1_in : p1 ∈ line[ℝ, p2, q2] := heq ▸ left_mem_affineSpan_pair ℝ p1 q1
      have hq1_in : q1 ∈ line[ℝ, p2, q2] := heq ▸ right_mem_affineSpan_pair ℝ p1 q1
      have h1 : evalL (dualLine t p1) (interL (dualLine t p2) (dualLine t q2)) = 0 := by
        rw [evalL_interL_dualLine t p2 q2 p1 (hnp_t p2 hp2 q2 hq2 hpq2), (mem_line_iff_det_zero hpq2).mp hp1_in, zero_div]
      have h2 : evalL (dualLine t q1) (interL (dualLine t p2) (dualLine t q2)) = 0 := by
        rw [evalL_interL_dualLine t p2 q2 q1 (hnp_t p2 hp2 q2 hq2 hpq2), (mem_line_iff_det_zero hpq2).mp hq1_in, zero_div]
      exact (eq_interL_of_evalL_zero (hnp_t p1 hp1 q1 hq1 hpq1) h1 h2).symm
    rw [← himg, Set.ncard_coe_finset, Finset.card_image_of_injOn hinj_L]
  have hN : 14 ≤ 𝒜.card := h𝒜_card.symm ▸ hn
  obtain ⟨m,hm⟩ := Finset.card_pos.mp (by omega : 0 < 𝒜.card)
  have cap (v : ℝ × ℝ) (hv : v ∈ verts 𝒜) := (hmult_bounds v hv).2
  have vk (k : ℕ) (hk : 2 ≤ k) : vertexCount 𝒜 k = (linesWithPointsFor k (S : Set ℝ²)).ncard :=
    hncard_eq k hk
  have e := exact_deficit hm hN hnz hnp cap
  have g := chamber_and_pair_identities hm hN hnz hnp cap
  rw [vk 2 (by decide), vk 4 (by decide)] at e
  rw [vk 3 (by decide), vk 4 (by decide), h𝒜_card] at g
  exact ⟨t,𝒜,m,rfl,hm,h𝒜_card,vk,fun l hl => five_marks_per_support hN hnz hnp cap hl,
    e,g.1,g.2⟩

end
end OMA.P_Erdos101_erdos_101_R22_H1.OriginalFaceData
