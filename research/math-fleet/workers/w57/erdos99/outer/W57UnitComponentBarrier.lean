import W57ActiveConnectivity

/-! Translation barriers for the exact unit components of a contact-maximal packing. -/

open Set Metric
open scoped Classical

namespace W57.ActiveConnectivity

variable {ι : Type*} [Fintype ι]

/-- Only unit contacts enter this maximum at a fixed feasible diameter budget. -/
def UnitMaximal (P : ι → ℂ) (D : ℝ) : Prop :=
  Feasible P D ∧ ∀ Q : ι → ℂ, Feasible Q D → (pairsAt Q 1).card ≤ (pairsAt P 1).card

theorem Maximal.unitMaximal {P : ι → ℂ} {D : ℝ} (h : Maximal P D) : UnitMaximal P D :=
  ⟨h.1,fun Q hQ => (h.2 Q hQ).1⟩

private theorem unit_no_gain {P Q : ι → ℂ} {D : ℝ} (hM : UnitMaximal P D) (hQ : Feasible Q D)
    (hfix : ∀ i j, i ≠ j → dist (P i) (P j) = 1 → dist (Q i) (Q j) = 1)
    {i j : ι} (hne : i ≠ j) (he : dist (Q i) (Q j) = 1) : dist (P i) (P j) = 1 := by
  classical
  have hmem (F : ι → ℂ) (e : ι × ι) :
      e ∈ pairsAt F 1 ↔ e.1 ≠ e.2 ∧ dist (F e.1) (F e.2) = 1 := by simp [pairsAt]
  have hsub : pairsAt P 1 ⊆ pairsAt Q 1 := by
    intro e he
    obtain ⟨hne,hd⟩ := (hmem _ _).mp he
    exact (hmem _ _).mpr ⟨hne,hfix _ _ hne hd⟩
  have heq := Finset.eq_of_subset_of_card_le hsub (hM.2 Q hQ)
  exact ((hmem P (i,j)).mp (heq.symm ▸ (hmem Q (i,j)).mpr ⟨hne,he⟩)).2

/-- A motion through the whole diameter budget only has to preserve unit contacts;
previous diameter pairs may shorten. -/
theorem unit_motion_feasible {T : Type*} [TopologicalSpace T] [PreconnectedSpace T]
    {P : ι → ℂ} {D : ℝ} (hM : UnitMaximal P D) (F : T → ι → ℂ) (a : T) (ha : F a = P)
    (hcont : ∀ i, Continuous fun t => F t i)
    (hupper : ∀ t i j, i ≠ j → dist (F t i) (F t j) ≤ D)
    (hfix : ∀ t i j, i ≠ j → dist (P i) (P j) = 1 → dist (F t i) (F t j) = 1) :
    ∀ t, Feasible (F t) D := by
  classical
  let J := {e : ι × ι // e.1 ≠ e.2 ∧ dist (P e.1) (P e.2) ≠ 1}
  let d (e : J) (t : T) := dist (F t e.val.1) (F t e.val.2)
  let C : Set T := ⋂ e : J, {t | 1 ≤ d e t}
  let U : Set T := ⋂ e : J, {t | 1 < d e t}
  have hc (e : J) : Continuous (d e) := (hcont _).dist (hcont _)
  have hclosed : IsClosed C := isClosed_iInter fun e =>
    isClosed_le (continuous_const : Continuous (fun _ : T => (1 : ℝ))) (hc e)
  have hopen : IsOpen U := isOpen_iInter_of_finite fun e =>
    isOpen_lt (continuous_const : Continuous (fun _ : T => (1 : ℝ))) (hc e)
  have hiff (t : T) : t ∈ C ↔ Feasible (F t) D := by
    constructor
    · intro ht i j hij
      refine ⟨?_,hupper t i j hij⟩
      by_cases he : dist (P i) (P j) = 1
      · exact (hfix t i j hij he).ge
      · exact mem_iInter.mp ht (⟨(i,j),hij,he⟩ : J)
    · intro ht
      exact mem_iInter.mpr fun e => (ht _ _ e.property.1).1
  have hCU : C = U := by
    apply Set.Subset.antisymm
    · intro t ht
      apply mem_iInter.mpr
      intro e
      have h := (hiff t).mp ht
      refine lt_of_le_of_ne (h _ _ e.property.1).1 ?_
      exact fun he => e.property.2 (unit_no_gain hM h (hfix t) e.property.1 he.symm)
    · intro t ht
      apply mem_iInter.mpr
      intro e
      change 1 ≤ d e t
      have hstrict : 1 < d e t := mem_iInter.mp ht e
      exact hstrict.le
  have hcl : IsClopen C := ⟨hclosed,hCU ▸ hopen⟩
  have hC := hcl.eq_univ ⟨a,(hiff a).mpr (ha ▸ hM.1)⟩
  intro t
  exact (hiff t).mp (hC ▸ Set.mem_univ t)

/-- For every translation that aligns a site of a union of unit components with
an outside site, some translated-to-fixed distance strictly exceeds the diameter. -/
theorem exists_far_across_translate {P : ι → ℂ} {D : ℝ} (hM : UnitMaximal P D) (S : Finset ι)
    (hcut : ∀ i ∈ S, ∀ j ∉ S, dist (P i) (P j) ≠ 1)
    {u w : ι} (hu : u ∈ S) (hw : w ∉ S) :
    ∃ i ∈ S, ∃ j ∉ S, D < dist (P i + (P w-P u)) (P j) := by
  classical
  by_contra! h
  let θ (t : ℝ) := max 0 (min 1 t)
  have hθ (t : ℝ) : 0 ≤ θ t ∧ θ t ≤ 1 :=
    ⟨le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩
  let shift (t : ℝ) := θ t • (P w-P u)
  let F (t : ℝ) (i : ι) := if i ∈ S then P i + shift t else P i
  have hzero : F 0 = P := by funext i; simp [F,shift,θ]
  have hcont (i : ι) : Continuous fun t => F t i := by
    by_cases hi : i ∈ S <;> simp [F,hi,shift,θ] <;> fun_prop
  have hbound (t : ℝ) (i : ι) (hi : i ∈ S) (j : ι) (hj : j ∉ S) :
      dist (P i + shift t) (P j) ≤ D := by
    have hij : i ≠ j := fun he => hj (he ▸ hi)
    have hs : P i + shift t ∈ segment ℝ (P i) (P i+(P w-P u)) := by
      refine ⟨1-θ t,θ t,sub_nonneg.mpr (hθ t).2,(hθ t).1,by ring,?_⟩
      change (1-θ t) • P i + θ t • (P i+(P w-P u)) = P i + θ t • (P w-P u)
      rw [sub_smul,one_smul,smul_add]
      abel
    exact (convex_closedBall (P j) D).segment_subset
      (Metric.mem_closedBall.mpr (hM.1 i j hij).2) (Metric.mem_closedBall.mpr (h i hi j hj)) hs
  have hupper (t : ℝ) (i j : ι) (hij : i ≠ j) : dist (F t i) (F t j) ≤ D := by
    by_cases hi : i ∈ S <;> by_cases hj : j ∈ S
    · simpa [F,hi,hj] using (hM.1 i j hij).2
    · simpa [F,hi,hj] using hbound t i hi j hj
    · simpa only [F,if_neg hi,if_pos hj,dist_comm (P i) (P j+shift t)] using hbound t j hj i hi
    · simpa [F,hi,hj] using (hM.1 i j hij).2
  have hfix (t : ℝ) (i j : ι) (_ : i ≠ j) (he : dist (P i) (P j) = 1) :
      dist (F t i) (F t j) = 1 := by
    by_cases hi : i ∈ S <;> by_cases hj : j ∈ S
    · simpa [F,hi,hj] using he
    · exact (hcut i hi j hj he).elim
    · exact (hcut j hj i hi ((dist_comm _ _).trans he)).elim
    · simpa [F,hi,hj] using he
  have hbad := (unit_motion_feasible hM F 0 hzero hcont hupper hfix 1 u w (fun he => hw (he ▸ hu))).1
  have heq : F 1 u = F 1 w := by simp [F,hu,hw,shift,θ]
  rw [heq,dist_self] at hbad
  linarith

noncomputable def siteEccentricity (P : ι → ℂ) (S : Finset ι) (hS : S.Nonempty) (u : ι) : ℝ :=
  (S.image (fun i => dist (P i) (P u))).max' (hS.image _)

/-- The best covering radius when the center is required to be one of the sites. -/
noncomputable def siteRadius (P : ι → ℂ) (S : Finset ι) (hS : S.Nonempty) : ℝ :=
  (S.image (siteEccentricity P S hS)).min' (hS.image _)

private theorem exists_site_center (P : ι → ℂ) (S : Finset ι) (hS : S.Nonempty) :
    ∃ u ∈ S, ∀ i ∈ S, dist (P i) (P u) ≤ siteRadius P S hS := by
  classical
  have hmem : siteRadius P S hS ∈ S.image (siteEccentricity P S hS) := Finset.min'_mem _ _
  obtain ⟨u,hu,he⟩ := Finset.mem_image.mp hmem
  refine ⟨u,hu,fun i hi => ?_⟩
  rw [← he]
  let f (j : ι) := dist (P j) (P u)
  exact Finset.le_max' (S.image f) (f i) (Finset.mem_image_of_mem f hi)

/-- Both discrete one-center radii are attained, and their sum must exceed D for
every nontrivial partition with no unit edge between its parts. -/
theorem diameter_lt_siteRadius_add {P : ι → ℂ} {D : ℝ} (hM : UnitMaximal P D) (S : Finset ι)
    (hcut : ∀ i ∈ S, ∀ j ∉ S, dist (P i) (P j) ≠ 1)
    (hS : S.Nonempty) (hT : Sᶜ.Nonempty) :
    D < siteRadius P S hS + siteRadius P Sᶜ hT := by
  classical
  obtain ⟨u,hu,hU⟩ := exists_site_center P S hS
  obtain ⟨w,hw,hW⟩ := exists_site_center P Sᶜ hT
  obtain ⟨i,hi,j,hj,hfar⟩ := exists_far_across_translate hM S hcut hu (Finset.mem_compl.mp hw)
  have htri := dist_triangle (P i + (P w - P u)) (P w) (P j)
  have he : dist (P i + (P w - P u)) (P w) = dist (P i) (P u) := by
    simp only [dist_eq_norm,show P i + (P w - P u) - P w = P i - P u by abel]
  rw [he,dist_comm (P w) (P j)] at htri
  exact hfar.trans_le (htri.trans (add_le_add (hU i hi) (hW j (Finset.mem_compl.mpr hj))))

#print axioms unit_motion_feasible
#print axioms exists_far_across_translate
#print axioms diameter_lt_siteRadius_add

private theorem exists_opposite_test (o z : ℂ) {s : ℝ} (hs : 0 ≤ s) :
    ∃ a : ℂ, dist a o = s ∧ dist z a = dist z o + s := by
  by_cases he : z = o
  · subst z
    have ha : dist (o+(s:ℂ)) o = s := by
      simp [dist_eq_norm,Complex.norm_real,Real.norm_of_nonneg hs]
    exact ⟨o+(s:ℂ),ha,by rw [dist_comm,ha,dist_self,zero_add]⟩
  · let d := dist z o
    have hd : 0 < d := dist_pos.mpr he
    let t := s/d
    have ht : 0 ≤ t := div_nonneg hs hd.le
    have htd : t*d = s := div_mul_cancel₀ _ hd.ne'
    let a := o-t • (z-o)
    have hnorm : ‖z-o‖ = d := (dist_eq_norm z o).symm
    have h₁ : a-o = -(t • (z-o)) := by dsimp [a]; abel
    have h₂ : z-a = (1+t) • (z-o) := by
      change z-(o-(t:ℂ)*(z-o)) = ((1+t:ℝ):ℂ)*(z-o)
      push_cast
      ring
    refine ⟨a,?_,?_⟩
    · rw [dist_eq_norm,h₁,norm_neg,norm_smul,Real.norm_eq_abs,abs_of_nonneg ht,hnorm,htd]
    · rw [dist_eq_norm,h₂,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by linarith : 0 ≤ 1+t),
        hnorm,add_mul,one_mul,htd]

/-- If an enclosing disk has radius R and the diameter hull is rho-covered, every
nonempty proper union of unit components has two sites farther than D-R-3 rho. -/
theorem component_span_of_cover {P : ι → ℂ} {D R ρ : ℝ} {o : ℂ}
    (hM : UnitMaximal P D) (S : Finset ι) (hS : S.Nonempty) (hT : Sᶜ.Nonempty)
    (hcut : ∀ i ∈ S, ∀ j ∉ S, dist (P i) (P j) ≠ 1)
    (hR : R < D) (hρ : 0 < ρ) (hencl : ∀ i, dist (P i) o ≤ R)
    (hcover : ∀ a : ℂ, (∀ i, dist a (P i) ≤ D) → ∃ i, dist a (P i) < ρ) :
    ∃ i ∈ S, ∃ j ∈ S, D-R-3*ρ < dist (P i) (P j) := by
  classical
  by_contra! hsmall
  obtain ⟨w,hw,hmin⟩ := Finset.exists_min_image Sᶜ (fun i => dist (P i) o) hT
  have hwS := Finset.mem_compl.mp hw
  let r := dist (P w) o
  have houter (j : ι) : dist (P j) (P w) ≤ R+r := by
    have hh := dist_triangle (P j) o (P w)
    rw [dist_comm o (P w)] at hh
    change dist (P j) (P w) ≤ R + dist (P w) o
    linarith only [hh,hencl j]
  have hfar (u : ι) (hu : u ∈ S) :
      ∃ i ∈ S, D < dist (P i) (P u) + (R+r) := by
    obtain ⟨i,hi,j,_,hh⟩ := exists_far_across_translate hM S hcut hu hwS
    have ht := dist_triangle (P i+(P w-P u)) (P w) (P j)
    have he : dist (P i+(P w-P u)) (P w) = dist (P i) (P u) := by
      simp only [dist_eq_norm,show P i+(P w-P u)-P w = P i-P u by abel]
    rw [he,dist_comm (P w) (P j)] at ht
    refine ⟨i,hi,?_⟩
    linarith only [hh,ht,houter j]
  by_cases hr : r ≤ ρ
  · obtain ⟨u,hu⟩ := hS
    obtain ⟨i,hi,hh⟩ := hfar u hu
    linarith [hsmall i hi u hu]
  have hr' : ρ < r := lt_of_not_ge hr
  have test (a : ℂ) (ha : dist a o ≤ D-R) : ∃ j, dist a (P j) < ρ := by
    apply hcover a
    intro j
    have ht := dist_triangle a o (P j)
    rw [dist_comm o (P j)] at ht
    linarith [hencl j]
  have central {j : ι} (hj : dist (P j) o < r) : j ∈ S := by
    by_contra hs
    exact hj.not_ge (hmin j (Finset.mem_compl.mpr hs))
  obtain ⟨u,hu0⟩ := test o (by rw [dist_self]; linarith)
  rw [dist_comm o (P u)] at hu0
  have hu := central (hu0.trans hr')
  let s := min (r-ρ) (D-R)
  have hs0 : 0 ≤ s := le_min (by linarith) (by linarith)
  have hbound (i : ι) (hi : i ∈ S) : dist (P i) o < D-R-3*ρ-s+ρ := by
    obtain ⟨a,ha,hopp⟩ := exists_opposite_test o (P i) hs0
    obtain ⟨j,hja⟩ := test a (ha.le.trans (min_le_right _ _))
    have hjr : dist (P j) o < r := by
      have ht := dist_triangle (P j) a o
      rw [dist_comm (P j) a,ha] at ht
      linarith [show s ≤ r-ρ from min_le_left _ _]
    have hh := dist_triangle (P i) (P j) a
    rw [hopp,dist_comm (P j) a] at hh
    linarith [hsmall i hi j (central hjr)]
  by_cases hwhich : r-ρ ≤ D-R
  · obtain ⟨i,hi,hbad⟩ := hfar u hu
    have hb := hbound i hi
    rw [show s = r-ρ from min_eq_left hwhich] at hb
    have ht := dist_triangle (P i) o (P u)
    rw [dist_comm o (P u)] at ht
    linarith
  · have hb := hbound u hu
    rw [show s = D-R from min_eq_right (le_of_not_ge hwhich)] at hb
    linarith [dist_nonneg (x := P u) (y := o)]

#print axioms component_span_of_cover

end W57.ActiveConnectivity
