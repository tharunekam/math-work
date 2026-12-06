import W57CircleTranslations

open Set Metric
open scoped Classical

namespace W57.GenericTranslation

/-- The intersection of two distinct unit circles has an explicit two-point cover. -/
private noncomputable def crossings (c d : ℂ) : Finset ℂ :=
  if h : ∃ z : ℂ, dist z c = 1 ∧ dist z d = 1 then {h.choose,c+d-h.choose} else ∅

private theorem mem_crossings {c d z : ℂ} (hne : c ≠ d)
    (hc : dist z c = 1) (hd : dist z d = 1) : z ∈ crossings c d := by
  classical
  let e : ∃ u : ℂ, dist u c = 1 ∧ dist u d = 1 := ⟨z,hc,hd⟩
  let x := e.choose
  have hx : dist x c = 1 ∧ dist x d = 1 := e.choose_spec
  have circle (v : ℂ) (hv : dist v c = 1 ∧ dist v d = 1) :
      ‖(v-c)+(c-d)‖ = ‖v-c‖ := by
    rw [show (v-c)+(c-d)=v-d by ring,← dist_eq_norm,← dist_eq_norm,hv.1,hv.2]
  have h := W57.CircleTranslations.start_eq_or_neg_end (x := x-c) (u := z-c)
    (t := c-d) (sub_ne_zero.mpr hne) (circle x hx) (circle z ⟨hc,hd⟩)
    (by rw [← dist_eq_norm,← dist_eq_norm,hx.1,hc])
  rw [crossings,dif_pos e]
  simp only [Finset.mem_insert,Finset.mem_singleton]
  change z = x ∨ z = c+d-x
  rcases h with he | he
  · left; linear_combination he
  · right; linear_combination he

/-- Perturb any nonzero point inside an open set so its entire real line
through zero misses a prescribed finite set away from the origin. -/
private theorem avoid_directions (B : Finset ℂ) {V : Set ℂ} (hV : IsOpen V)
    {q : ℂ} (hq : q ∈ V) (hq0 : q ≠ 0) :
    ∃ t ∈ V, ∀ s : ℝ, s ≠ 0 → s • t ∉ B := by
  classical
  let T (a : ℝ) := (1+(a:ℂ)*Complex.I)*q
  let slope (z : ℂ) := (z/q).im / (z/q).re
  have continuousT : Continuous T := by dsimp [T]; fun_prop
  have h0 : (0:ℝ) ∈ T ⁻¹' V := by simpa [T] using hq
  obtain ⟨r,hr,hrT⟩ := Metric.isOpen_iff.mp (hV.preimage continuousT) 0 h0
  obtain ⟨a,ha,havoid⟩ := (Set.Ioo_infinite hr).exists_notMem_finset (B.image slope)
  have hat : T a ∈ V := hrT (by simpa [mem_ball,Real.dist_eq,abs_of_pos ha.1] using ha.2)
  refine ⟨T a,hat,?_⟩
  intro s hs hb
  have he : (s • T a)/q = (s:ℂ)*(1+(a:ℂ)*Complex.I) := by
    rw [Complex.real_smul]
    dsimp [T]
    field_simp
  have hsl : slope (s • T a) = a := by
    dsimp only [slope]
    rw [he]
    simp [Complex.mul_re,Complex.mul_im,hs]
  exact havoid (hsl ▸ Finset.mem_image_of_mem slope hb)

/-- Arbitrarily near a nonzero displacement feasible for all cross-diameter
constraints, choose one whose radial path never contacts two distinct unit circles
simultaneously. All upper constraints at the new displacement are strict. -/
theorem exists_clean_translation_near {C : Finset ℂ} {D : ℝ} {t₀ : ℂ} (ht0 : t₀ ≠ 0)
    (hstart : ∀ c ∈ C, 1 < dist 0 c ∧ dist 0 c ≤ D)
    (hend : ∀ c ∈ C, dist t₀ c ≤ D) {r : ℝ} (hr : 0 < r) :
    ∃ t : ℂ, dist t t₀ < r ∧ (∀ c ∈ C, dist t c < D) ∧
      ∀ s ∈ Set.Icc (0:ℝ) 1, ∀ c ∈ C, ∀ d ∈ C,
        dist (s • t) c = 1 → dist (s • t) d = 1 → c = d := by
  classical
  let a := min 1 r / (2*(‖t₀‖+1))
  have ha : 0 < a := div_pos (lt_min zero_lt_one hr) (by positivity)
  have he : a*(2*(‖t₀‖+1)) = min 1 r := div_mul_cancel₀ _ (by positivity)
  have hal : a < 1 := by
    nlinarith only [he,min_le_left (1:ℝ) r,mul_nonneg ha.le (norm_nonneg t₀)]
  have hnear : a*‖t₀‖ < r := by
    nlinarith only [he,min_le_right (1:ℝ) r,ha,mul_nonneg ha.le (norm_nonneg t₀)]
  let q := (1-a) • t₀
  have hq0 : q ≠ 0 := smul_ne_zero (sub_pos.mpr hal).ne' ht0
  let V := ball t₀ r ∩ ⋂ c : ↥C, ball (c:ℂ) D
  have openV : IsOpen V := isOpen_ball.inter (isOpen_iInter_of_finite fun _ => isOpen_ball)
  have hq : q ∈ V := by
    constructor
    · apply mem_ball.mpr
      have hv : q-t₀ = (-a) • t₀ := by
        change (1-a) • t₀ - t₀ = (-a) • t₀
        rw [sub_smul,one_smul,neg_smul]
        abel
      rw [dist_eq_norm,hv,norm_smul,Real.norm_eq_abs,abs_neg,abs_of_pos ha]
      exact hnear
    · apply mem_iInter.mpr
      intro c
      have h := combo_mem_ball_of_ne (mem_closedBall.mpr (hstart c c.property).2)
        (mem_closedBall.mpr (hend c c.property)) ht0.symm ha (sub_pos.mpr hal)
        (by ring : a+(1-a)=1)
      simpa only [smul_zero,zero_add] using h
  let B := C.biUnion (fun c => C.biUnion (crossings c))
  obtain ⟨t,ht,havoid⟩ := avoid_directions B openV hq hq0
  refine ⟨t,ht.1,fun c hc => mem_iInter.mp ht.2 ⟨c,hc⟩,?_⟩
  intro s hs c hc d hd hsc hsd
  by_contra hne
  by_cases he0 : s = 0
  · subst s
    rw [zero_smul] at hsc
    exact (hstart c hc).1.ne hsc.symm
  · exact havoid s he0 (Finset.mem_biUnion.mpr ⟨c,hc,Finset.mem_biUnion.mpr
      ⟨d,hd,mem_crossings hne hsc hsd⟩⟩)

/-- The chosen colliding pair still has final distance strictly below one. -/
theorem exists_clean_translation {C : Finset ℂ} {D : ℝ} {t₀ : ℂ} (ht0 : t₀ ≠ 0)
    (hstart : ∀ c ∈ C, 1 < dist 0 c ∧ dist 0 c ≤ D)
    (hend : ∀ c ∈ C, dist t₀ c ≤ D) :
    ∃ t : ℂ, dist t t₀ < 1 ∧ (∀ c ∈ C, dist t c < D) ∧
      ∀ s ∈ Set.Icc (0:ℝ) 1, ∀ c ∈ C, ∀ d ∈ C,
        dist (s • t) c = 1 → dist (s • t) d = 1 → c = d :=
  exists_clean_translation_near ht0 hstart hend zero_lt_one

#print axioms exists_clean_translation_near
#print axioms exists_clean_translation

end W57.GenericTranslation
