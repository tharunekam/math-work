import FourSupportStrips
import FormalConjecturesForMathlib.Geometry.«2d»

/-! Counts the canonical four-point lines in the parallel-strip estimate. -/

namespace FourPointLines.StripCuts
open Finset EuclideanGeometry
open scoped Classical

noncomputable def lineSupport (S : Finset StripPlane) (L : AffineSubspace ℝ StripPlane) :
    Finset S := S.attach.filter fun x => x.val ∈ L

theorem mem_lineSupport {S : Finset StripPlane} {L : AffineSubspace ℝ StripPlane} {x : S} :
    x ∈ lineSupport S L ↔ x.val ∈ L := by simp [lineSupport]

theorem inter_ncard_lineSupport (S : Finset StripPlane) (L : AffineSubspace ℝ StripPlane) :
    ((L : Set StripPlane) ∩ (S : Set StripPlane)).ncard = (lineSupport S L).card := by
  classical
  have hset : ((S.filter (fun x => x ∈ L) : Finset StripPlane) : Set StripPlane) =
      (L : Set StripPlane) ∩ (S : Set StripPlane) := by ext x; simp [and_comm]
  rw [← hset, Set.ncard_coe_finset]
  symm
  apply Finset.card_bij (fun x _ => x.val)
  · intro x hx
    exact Finset.mem_filter.mpr ⟨x.property, mem_lineSupport.mp hx⟩
  · intro x _ y _ he
    exact Subtype.ext he
  · intro y hy
    obtain ⟨hyS, hyL⟩ := Finset.mem_filter.mp hy
    exact ⟨⟨y, hyS⟩, mem_lineSupport.mpr hyL, rfl⟩

noncomputable def fourLines (S : Finset StripPlane) : Finset (AffineSubspace ℝ StripPlane) := by
  classical
  exact ((((S ×ˢ S).filter fun pq => pq.1 ≠ pq.2).image fun pq =>
    line[ℝ, pq.1, pq.2]).filter fun L => (lineSupport S L).card = 4)

theorem mem_fourLines {S : Finset StripPlane} {L : AffineSubspace ℝ StripPlane} :
    L ∈ fourLines S ↔ (∃ p ∈ S, ∃ q ∈ S, p ≠ q ∧ line[ℝ, p, q] = L) ∧
      (lineSupport S L).card = 4 := by
  classical
  simp only [fourLines, Finset.mem_filter, Finset.mem_image, Finset.mem_product, Prod.exists]
  constructor
  · rintro ⟨⟨p, q, ⟨⟨hp, hq⟩, hpq⟩, he⟩, hc⟩
    exact ⟨⟨p, hp, q, hq, hpq, he⟩, hc⟩
  · rintro ⟨⟨p, hp, q, hq, hpq, he⟩, hc⟩
    exact ⟨⟨p, q, ⟨⟨hp, hq⟩, hpq⟩, he⟩, hc⟩

theorem canonical_fourLines_card (S : Finset StripPlane) :
    (linesWithPointsFor 4 (S : Set StripPlane)).ncard = (fourLines S).card := by
  have he : (fourLines S : Set (AffineSubspace ℝ StripPlane)) = linesWithPointsFor 4 (S : Set StripPlane) := by
    ext L
    change L ∈ fourLines S ↔
      (∃ p ∈ (S : Set StripPlane), ∃ q ∈ (S : Set StripPlane), ∃ _ : p ≠ q, line[ℝ, p, q] = L) ∧
        ((L : Set StripPlane) ∩ (S : Set StripPlane)).ncard = 4
    rw [mem_fourLines, inter_ncard_lineSupport]
    constructor <;> rintro ⟨⟨p,hp,q,hq,hne,he⟩,hc⟩ <;> exact ⟨⟨p,hp,q,hq,hne,he⟩,hc⟩
  rw [← he, Set.ncard_coe_finset]

theorem fourLine_collinear {S : Finset StripPlane} {L : AffineSubspace ℝ StripPlane}
    (hl : L ∈ fourLines S) : Collinear ℝ (L : Set StripPlane) := by
  obtain ⟨⟨p, _, q, _, _, rfl⟩, _⟩ := mem_fourLines.mp hl
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  refine ⟨p, q - p, fun x hx => ?_⟩
  obtain ⟨t, ht⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hx
  refine ⟨t, ?_⟩
  rw [← ht, AffineMap.lineMap_apply, vsub_eq_sub]

theorem eq_fourLines_of_shared {S : Finset StripPlane} {L K : AffineSubspace ℝ StripPlane}
    (hL : L ∈ fourLines S) (hK : K ∈ fourLines S) {x y : S} (hne : x ≠ y)
    (hxL : x ∈ lineSupport S L) (hyL : y ∈ lineSupport S L)
    (hxK : x ∈ lineSupport S K) (hyK : y ∈ lineSupport S K) : L = K := by
  have hxy : x.val ≠ y.val := fun e => hne (Subtype.ext e)
  have hx₁ := mem_lineSupport.mp hxL
  have hy₁ := mem_lineSupport.mp hyL
  have hx₂ := mem_lineSupport.mp hxK
  have hy₂ := mem_lineSupport.mp hyK
  ext z
  constructor
  · intro hz
    exact (affineSpan_pair_le_of_mem_of_mem hx₂ hy₂)
      ((fourLine_collinear hL).mem_affineSpan_of_mem_of_ne hx₁ hy₁ hz hxy)
  · intro hz
    exact (affineSpan_pair_le_of_mem_of_mem hx₁ hy₁)
      ((fourLine_collinear hK).mem_affineSpan_of_mem_of_ne hx₂ hy₂ hz hxy)

theorem lineSupport_injOn (S : Finset StripPlane) :
    Set.InjOn (lineSupport S) (fourLines S : Set (AffineSubspace ℝ StripPlane)) := by
  intro L hL K hK he
  have hcard := (mem_fourLines.mp hL).2
  obtain ⟨x, hx, y, hy, hne⟩ := Finset.one_lt_card.mp (show 1 < (lineSupport S L).card by omega)
  exact eq_fourLines_of_shared hL hK hne hx hy (he ▸ hx) (he ▸ hy)

noncomputable def allSupports (S : Finset StripPlane) : Finset (Finset S) :=
  (fourLines S).image (lineSupport S)

theorem allSupports_card (S : Finset StripPlane) :
    (allSupports S).card = (linesWithPointsFor 4 (S : Set StripPlane)).ncard :=
  (Finset.card_image_of_injOn (lineSupport_injOn S)).trans (canonical_fourLines_card S).symm

theorem allSupports_four {S : Finset StripPlane} {A : Finset S} (hA : A ∈ allSupports S) :
    A.card = 4 := by
  obtain ⟨L, hL, rfl⟩ := Finset.mem_image.mp hA
  exact (mem_fourLines.mp hL).2

theorem allSupports_unique (S : Finset StripPlane) : supportsUnique (allSupports S) := by
  intro A hA B hB x hx y hy hne hxB hyB
  obtain ⟨L, hL, rfl⟩ := Finset.mem_image.mp hA
  obtain ⟨K, hK, rfl⟩ := Finset.mem_image.mp hB
  exact congrArg (lineSupport S) (eq_fourLines_of_shared hL hK hne hx hy hxB hyB)

noncomputable def stripFourLines (S : Finset StripPlane) (c s t v : ℝ) :
    Finset (AffineSubspace ℝ StripPlane) := by
  classical
  exact (fourLines S).filter fun L => ∃ a ∈ lineSupport S L, ∃ b ∈ lineSupport S L,
    ∃ d ∈ lineSupport S L, ∃ e ∈ lineSupport S L,
      fourStrips s t v (abscissa c a.val) (abscissa c b.val) (abscissa c d.val) (abscissa c e.val)

theorem stripFourLines_card (S : Finset StripPlane) (c s t v : ℝ) :
    (hitSupports (allSupports S) (fun x : S => abscissa c x.val) s t v).card =
      (stripFourLines S c s t v).card := by
  classical
  unfold hitSupports allSupports stripFourLines
  rw [Finset.filter_image]
  apply Finset.card_image_of_injOn
  exact fun _ hx _ hy he => lineSupport_injOn S (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hy).1 he

/-- Parallel strips for the canonical Erdős 101 four-point-line count. -/
theorem canonical_four_line_strips (S : Finset StripPlane) {m : ℕ}
    (hS : S.card = m + 1) (hm : 0 < m)
    (hpos : 0 < (linesWithPointsFor 4 (S : Set StripPlane)).ncard) :
    ∃ c s t v : ℝ, Set.InjOn (abscissa c) (S : Set StripPlane) ∧ s < t ∧ t < v ∧
      (S.filter (fun x => s < abscissa c x ∧ abscissa c x < t)).card =
        2 * (linesWithPointsFor 4 (S : Set StripPlane)).ncard / (3 * m) + 1 ∧
      4 * (linesWithPointsFor 4 (S : Set StripPlane)).ncard ^ 3 ≤
        27 * m ^ 4 * (stripFourLines S c s t v).card := by
  have hD : (allSupports S).Nonempty := Finset.card_pos.mp (by rw [allSupports_card]; exact hpos)
  obtain ⟨c, s, t, v, hi, hst, htv, hmid, hcount⟩ :=
    plane_four_support_strips S (allSupports S) hS hD hm (fun _ h => allSupports_four h) (allSupports_unique S)
  rw [allSupports_card] at hmid hcount
  rw [stripFourLines_card] at hcount
  exact ⟨c, s, t, v, hi, hst, htv, hmid, hcount⟩

/-- Real four-line density passes to the four separated strips with an explicit cubic loss. -/
theorem canonical_density_strips (S : Finset StripPlane) {δ : ℝ} (hδ : 0 < δ)
    (hcard : 2 ≤ S.card)
    (hdense : δ * (S.card : ℝ) ^ 2 ≤ ((linesWithPointsFor 4 (S : Set StripPlane)).ncard : ℝ)) :
    ∃ c s t v : ℝ, Set.InjOn (abscissa c) (S : Set StripPlane) ∧ s < t ∧ t < v ∧
      (S.filter (fun x => s < abscissa c x ∧ abscissa c x < t)).card =
        2 * (linesWithPointsFor 4 (S : Set StripPlane)).ncard / (3 * (S.card - 1)) + 1 ∧
      (4 / 27 : ℝ) * δ ^ 3 * (S.card : ℝ) ^ 2 ≤ ((stripFourLines S c s t v).card : ℝ) := by
  let M := (linesWithPointsFor 4 (S : Set StripPlane)).ncard
  let m := S.card - 1
  have hm : 0 < m := by dsimp [m]; omega
  have hs : S.card = m + 1 := by dsimp [m]; omega
  have hn : 0 < (S.card : ℝ) := by exact_mod_cast (show 0 < S.card by omega)
  have hM : 0 < (M : ℝ) := lt_of_lt_of_le (mul_pos hδ (sq_pos_of_pos hn)) hdense
  obtain ⟨c, s, t, v, hi, hst, htv, hmid, hcount⟩ :=
    canonical_four_line_strips S hs hm (show 0 < M by exact_mod_cast hM)
  refine ⟨c, s, t, v, hi, hst, htv, hmid, ?_⟩
  let Q := (stripFourLines S c s t v).card
  change 4 * M ^ 3 ≤ 27 * m ^ 4 * Q at hcount
  have hcountR : 4 * (M : ℝ) ^ 3 ≤ 27 * (m : ℝ) ^ 4 * (Q : ℝ) := by exact_mod_cast hcount
  have hmle : (m : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast (show m ≤ S.card by omega)
  have hm4 : (m : ℝ) ^ 4 ≤ (S.card : ℝ) ^ 4 := pow_le_pow_left₀ (by positivity) hmle 4
  have hlow : (δ * (S.card : ℝ) ^ 2) ^ 3 ≤ (M : ℝ) ^ 3 :=
    pow_le_pow_left₀ (mul_nonneg hδ.le (sq_nonneg _)) hdense 3
  have hchain : 4 * (δ * (S.card : ℝ) ^ 2) ^ 3 ≤ 27 * (S.card : ℝ) ^ 4 * (Q : ℝ) := by
    calc
      _ ≤ 4 * (M : ℝ) ^ 3 := mul_le_mul_of_nonneg_left hlow (by norm_num)
      _ ≤ 27 * (m : ℝ) ^ 4 * (Q : ℝ) := hcountR
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm4 (by norm_num)) (Nat.cast_nonneg Q)
  change (4 / 27 : ℝ) * δ ^ 3 * (S.card : ℝ) ^ 2 ≤ (Q : ℝ)
  by_contra! hbad
  have hstrict := mul_lt_mul_of_pos_right hbad (pow_pos hn 4)
  nlinarith only [hchain, hstrict]

end FourPointLines.StripCuts
