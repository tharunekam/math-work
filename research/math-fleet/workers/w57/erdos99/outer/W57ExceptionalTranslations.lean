import W57TriangleFreeTranslationBarrier

open Set Metric
open scoped Classical

namespace W57.ActiveConnectivity

variable {ι : Type*} [Fintype ι]

/-- The convex set of shifts satisfying all cross-diameter inequalities. -/
def translationLens (C : Finset ℂ) (D : ℝ) : Set ℂ :=
  {t | ∀ d ∈ C, dist t d ≤ D}

theorem convex_translationLens (C : Finset ℂ) (D : ℝ) : Convex ℝ (translationLens C D) := by
  intro x hx y hy a b ha hb hab d hd
  exact convex_closedBall (d : ℂ) D (mem_closedBall.mpr (hx d hd))
    (mem_closedBall.mpr (hy d hd)) ha hb hab

/-- Strict convexity makes the touching shift unique for each cross displacement. -/
theorem unique_translation_contact {C : Finset ℂ} {D : ℝ} {c x y : ℂ}
    (hgap : ∀ t ∈ translationLens C D, ∀ d ∈ C, 1 ≤ dist t d)
    (hc : c ∈ C) (hx : x ∈ translationLens C D) (hy : y ∈ translationLens C D)
    (hxc : dist x c = 1) (hyc : dist y c = 1) : x = y := by
  by_contra hne
  have hmid := convex_translationLens C D hx hy (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (1:ℝ)/2+1/2=1)
  have hstrict := combo_mem_ball_of_ne (mem_closedBall.mpr hxc.le)
    (mem_closedBall.mpr hyc.le) hne (by norm_num : (0:ℝ) < 1/2)
    (by norm_num : (0:ℝ) < 1/2) (by norm_num : (1:ℝ)/2+1/2=1)
  exact (not_lt_of_ge (hgap _ hmid c hc)) (mem_ball.mp hstrict)

/-- Among all diameter-feasible shifts, the shifts that create new unit edges form
a finite set, with at most one shift per distinct cross displacement. -/
theorem finite_exceptional_translations {P : ι → ℂ} {D : ℝ} (hM : TriangleFreeMaximal P D)
    (S : Finset ι) (hcut : ∀ i ∈ S, ∀ j ∉ S, dist (P i) (P j) ≠ 1) :
    ∃ E : Finset ℂ, E.card ≤ (crossCenters P S).card ∧
      ∀ t : ℂ, t ∈ E ↔ t ∈ translationLens (crossCenters P S) D ∧
        ∃ c ∈ crossCenters P S, dist t c = 1 := by
  classical
  let C := crossCenters P S
  let L := translationLens C D
  let H (c : ℂ) := ∃ t ∈ L, dist t c = 1
  let f (c : ℂ) := if h : H c then h.choose else 0
  let T := C.filter H
  have hgap : ∀ t ∈ L, ∀ c ∈ C, 1 ≤ dist t c :=
    triangleFree_translation_separated hM S hcut
  have hspec (c : ℂ) (hc : H c) : f c ∈ L ∧ dist (f c) c = 1 := by
    simpa only [f, dif_pos hc] using hc.choose_spec
  refine ⟨T.image f, Finset.card_image_le.trans (Finset.card_filter_le _ _), ?_⟩
  intro t
  constructor
  · intro ht
    obtain ⟨c,hc,rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨hC,hH⟩ := Finset.mem_filter.mp hc
    exact ⟨(hspec c hH).1,c,hC,(hspec c hH).2⟩
  · rintro ⟨ht,c,hc,he⟩
    have hh : H c := ⟨t,ht,he⟩
    have hf := hspec c hh
    have eq := unique_translation_contact hgap hc hf.1 ht hf.2 he
    exact Finset.mem_image.mpr ⟨c, Finset.mem_filter.mpr ⟨hc,hh⟩, eq⟩

#print axioms unique_translation_contact
#print axioms finite_exceptional_translations

end W57.ActiveConnectivity
