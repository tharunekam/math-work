import W57AnchoredDilation

open Set Metric Filter
open scoped Topology

namespace W57.OneContactSpectrum

open W57.AnchoredDilation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def admissible (A : Finset E) : Prop :=
  (∀ x ∈ A, ∀ y ∈ A, x ≠ y → 1 ≤ dist x y) ∧
  ∃ p ∈ A, ∃ q ∈ A, dist p q = 1

def oneEdge (A : Finset E) (p q : E) : Prop :=
  p ∈ A ∧ q ∈ A ∧ dist p q = 1 ∧
  (∀ x ∈ A, ∀ y ∈ A, x ≠ y → 1 ≤ dist x y) ∧
  (∀ x ∈ A, ∀ y ∈ A, dist x y = 1 → (x=p ∧ y=q) ∨ (x=q ∧ y=p))

noncomputable def cloud (A : Finset E) (p q : E) (s : ℝ) : Finset E := by
  classical
  exact A.image (move p q s)

noncomputable def diameterAt (A : Finset E) (p q : E) (s : ℝ) : ℝ :=
  diam (cloud A p q s : Set E)

private theorem mem_cloud {A : Finset E} {p q : E} {s : ℝ} {x : E} :
    x ∈ cloud A p q s ↔ ∃ a ∈ A, move p q s a = x := by
  classical
  unfold cloud
  exact Finset.mem_image

private theorem image_mem {A : Finset E} (p q : E) (s : ℝ) {x : E} (hx : x ∈ A) :
    move p q s x ∈ cloud A p q s := mem_cloud.mpr ⟨x,hx,rfl⟩

private theorem at_zero (A : Finset E) (p q : E) :
    diameterAt A p q 0 = diam (A : Set E) := by
  classical
  have h : cloud A p q 0 = A := by ext x; simp [cloud,move]
  rw [diameterAt,h]

private theorem third {A : Finset E} (p q : E) (hN : 3 ≤ A.card) :
    ∃ r ∈ A, r ≠ p ∧ r ≠ q := by
  classical
  by_contra! h
  have hsub : A ⊆ {p,q} := by
    intro r hr
    rcases eq_or_ne r p with he | hn
    · simp [he]
    · simp [h r hr hn]
  have hcard := Finset.card_le_card hsub
  have hpair := Finset.card_insert_le p ({q} : Finset E)
  simp only [Finset.card_singleton] at hpair
  omega

private theorem output_of_positive (A : Finset E) {p q : E} (hp : p ∈ A) (hq : q ∈ A)
    (hu : dist p q = 1) (hsep : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → 1 ≤ dist x y)
    {s : ℝ} (hs : 0 < s) : (cloud A p q s).card = A.card ∧ oneEdge (cloud A p q s) p q := by
  classical
  let f := move p q s
  have h₁ : f p = p := fixed s (Or.inl rfl)
  have h₂ : f q = q := fixed s (Or.inr rfl)
  have hkeep {x y : E} (hx : x ∈ A) (hy : y ∈ A) (hne : x ≠ y) : 1 ≤ dist (f x) (f y) :=
    (hsep x hx y hy hne).trans (contact_slack hu hs.le (hsep x hx y hy hne)).1
  have hinj : Set.InjOn f (A : Set E) := by
    intro x hx y hy he
    by_contra hne
    have hb := hkeep hx hy hne
    rw [he,dist_self] at hb
    linarith
  refine ⟨Finset.card_image_of_injOn hinj,mem_cloud.mpr ⟨p,hp,h₁⟩,
    mem_cloud.mpr ⟨q,hq,h₂⟩,hu,?_,?_⟩
  · intro x hx y hy hne
    obtain ⟨a,ha,rfl⟩ := mem_cloud.mp hx
    obtain ⟨b,hb,rfl⟩ := mem_cloud.mp hy
    exact hkeep ha hb (fun he => hne (congrArg f he))
  · intro x hx y hy hunit
    obtain ⟨a,ha,rfl⟩ := mem_cloud.mp hx
    obtain ⟨b,hb,rfl⟩ := mem_cloud.mp hy
    have hne : a ≠ b := by intro h; rw [h,dist_self] at hunit; norm_num at hunit
    have hd := hsep a ha b hb hne
    have hab : (a=p ∨ a=q) ∧ (b=p ∨ b=q) := by
      by_contra! h
      have hbad : ¬(a=p ∨ a=q) ∨ ¬(b=p ∨ b=q) := by tauto
      have hstrict := (contact_slack hu hs.le hd).2 hbad
      linarith only [hstrict,hunit,hs,hd]
    rcases hab with ⟨ha',hb'⟩
    rcases ha' with hap | haq <;> rcases hb' with hbp | hbq
    · exact (hne (hap.trans hbp.symm)).elim
    · exact Or.inl ⟨(congrArg f hap).trans h₁,(congrArg f hbq).trans h₂⟩
    · exact Or.inr ⟨(congrArg f haq).trans h₂,(congrArg f hbp).trans h₁⟩
    · exact (hne (haq.trans hbq.symm)).elim

/-- The diameter of the moving finite set is Lipschitz in its real parameter. -/
theorem continuous_diameterAt (A : Finset E) (p q : E) : Continuous (diameterAt A p q) := by
  classical
  let B := A.image (base p q)
  let K := diam (A : Set E) + diam (B : Set E)
  have hk : 0 ≤ K := add_nonneg diam_nonneg diam_nonneg
  have bound (s t : ℝ) : diameterAt A p q s ≤ diameterAt A p q t + |s-t| *K := by
    apply diam_le_of_forall_dist_le (add_nonneg diam_nonneg (mul_nonneg (abs_nonneg _) hk))
    intro x hx y hy
    obtain ⟨a,ha,rfl⟩ := mem_cloud.mp hx
    obtain ⟨b,hb,rfl⟩ := mem_cloud.mp hy
    have hvec : move p q s a - move p q s b = (move p q t a - move p q t b) +
        (s-t) • ((a-b)-(base p q a-base p q b)) := by unfold move; module
    have hnorm : ‖(a-b)-(base p q a-base p q b)‖ ≤ K := by
      refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
      · rw [← dist_eq_norm]
        exact dist_le_diam_of_mem A.finite_toSet.isBounded ha hb
      · rw [← dist_eq_norm]
        exact dist_le_diam_of_mem B.finite_toSet.isBounded
          (Finset.mem_image_of_mem _ ha) (Finset.mem_image_of_mem _ hb)
    have htd : dist (move p q t a) (move p q t b) ≤ diameterAt A p q t :=
      dist_le_diam_of_mem (cloud A p q t).finite_toSet.isBounded (image_mem p q t ha) (image_mem p q t hb)
    rw [dist_eq_norm] at htd ⊢
    rw [hvec]
    refine (norm_add_le _ _).trans (add_le_add htd ?_)
    rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left hnorm (abs_nonneg _)
  apply LipschitzWith.continuous (K := ⟨K,hk⟩)
  apply LipschitzWith.of_dist_le_mul
  intro s t
  change |diameterAt A p q s - diameterAt A p q t| ≤ K*|s-t|
  have h₁ := bound s t
  have h₂ := bound t s
  rw [abs_sub_comm t s] at h₂
  exact abs_le.mpr ⟨by nlinarith only [h₂],by nlinarith only [h₁]⟩

/-- Each larger prescribed diameter is achieved at the same cardinality and
with exactly one unoriented unit edge, whose two sites are unchanged. -/
theorem realize_larger {A : Finset E} {p q : E} (hp : p ∈ A) (hq : q ∈ A) (hu : dist p q = 1)
    (hs : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → 1 ≤ dist x y) (hN : 3 ≤ A.card)
    {d : ℝ} (hd : diam (A : Set E) < d) :
    ∃ B : Finset E, B.card = A.card ∧ oneEdge B p q ∧ diam (B : Set E) = d := by
  have hdpos : 0 < d := lt_of_le_of_lt diam_nonneg hd
  obtain ⟨r,hr,hrp,hrq⟩ := third p q hN
  have hpair := (contact_slack hu (by positivity : 0 ≤ 2*d) (hs r hr p hp hrp)).2
    (Or.inl (show ¬(r=p ∨ r=q) by tauto))
  have hmax : dist (move p q (2*d) r) (move p q (2*d) p) ≤ diameterAt A p q (2*d) :=
    dist_le_diam_of_mem (cloud A p q (2*d)).finite_toSet.isBounded
      (image_mem p q (2*d) hr) (image_mem p q (2*d) hp)
  have hlast : d ≤ diameterAt A p q (2*d) := by linarith [dist_nonneg (x := r) (y := p)]
  have hfirst : diameterAt A p q 0 < d := by rw [at_zero]; exact hd
  obtain ⟨s,hmem,he⟩ := intermediate_value_Icc (show 0 ≤ 2*d by positivity)
    (continuous_diameterAt A p q).continuousOn (show d ∈ Set.Icc _ _ from ⟨hfirst.le,hlast⟩)
  have hpos : 0 < s := by
    by_contra! hn
    have hz : s = 0 := le_antisymm hn hmem.1
    rw [hz] at he
    exact (ne_of_lt hfirst) he
  have hout := output_of_positive A hp hq hu hs hpos
  exact ⟨cloud A p q s,hout.1,hout.2,he⟩

private theorem base_distance {p q : E} (hu : dist p q = 1) (x y : E) :
    dist (base p q x) (base p q y) ≤ 1 := by
  classical
  have rad (z : E) : dist (base p q z) (AnchoredDilation.center p q) ≤ 1/2 := by
    by_cases hz : z=p ∨ z=q
    · simp only [base,if_pos hz]
      rcases hz with hzp | hzq
      · rw [hzp,dist_eq_norm,show p-AnchoredDilation.center p q = (1/2:ℝ) • (p-q) by unfold AnchoredDilation.center; module,
          norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2),← dist_eq_norm,hu]
        norm_num
      · rw [hzq,dist_eq_norm,show q-AnchoredDilation.center p q = (1/2:ℝ) • (q-p) by unfold AnchoredDilation.center; module,
          norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2),← dist_eq_norm,dist_comm q p,hu]
        norm_num
    · simp [base,hz]
  have h₁ := rad x
  have h₂ := rad y
  rw [dist_comm (base p q y) (AnchoredDilation.center p q)] at h₂
  exact (dist_triangle _ (AnchoredDilation.center p q) _).trans (by linarith only [h₁,h₂])

/-- A one-contact configuration of at least three sites always has a strict
same-cardinality admissible competitor. -/
theorem contract_oneEdge {A : Finset E} {p q : E} (hA : oneEdge A p q) (hN : 3 ≤ A.card) :
    ∃ B : Finset E, B.card = A.card ∧ admissible B ∧ diam (B : Set E) < diam (A : Set E) := by
  classical
  obtain ⟨hp,hq,hu,hsep,he⟩ := hA
  obtain ⟨r,hr,hrp,hrq⟩ := third p q hN
  have hfar : 1 < dist r p := by
    apply lt_of_le_of_ne (hsep r hr p hp hrp)
    intro h
    rcases he r hr p hp h.symm with hx | hx
    · exact hrp hx.1
    · exact hrq hx.1
  let D := diam (A : Set E)
  have hD : 1 < D := hfar.trans_le (dist_le_diam_of_mem A.finite_toSet.isBounded hr hp)
  have survive : ∀ᶠ s : ℝ in 𝓝 0, ∀ x ∈ A, ∀ y ∈ A, x ≠ y →
      1 ≤ dist (move p q s x) (move p q s y) := by
    apply A.eventually_all.mpr
    intro x hx
    apply A.eventually_all.mpr
    intro y hy
    by_cases hxy : x=y
    · exact Filter.Eventually.of_forall fun _ h => (h hxy).elim
    by_cases hunit : dist x y = 1
    · have hanchors := he x hx y hy hunit
      have hxa : x=p ∨ x=q := hanchors.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1)
      have hya : y=p ∨ y=q := hanchors.elim (fun h => Or.inr h.2) (fun h => Or.inl h.2)
      exact Filter.Eventually.of_forall fun s _ => by rw [fixed s hxa,fixed s hya,hunit]
    · have hstrict := lt_of_le_of_ne (hsep x hx y hy hxy) (fun h => hunit h.symm)
      have hc : Continuous (fun s : ℝ => dist (move p q s x) (move p q s y)) := by
        unfold move
        fun_prop
      have h₀ : 1 < dist (move p q 0 x) (move p q 0 y) := by simpa [move] using hstrict
      have hgood : ∀ᶠ s : ℝ in 𝓝 0, 1 < dist (move p q s x) (move p q s y) :=
        hc.continuousAt.eventually (lt_mem_nhds h₀)
      exact hgood.mono fun _ h _ => h.le
  obtain ⟨ε,hε,hball⟩ := Metric.eventually_nhds_iff.mp survive
  let δ := min (ε/2) (1/2:ℝ)
  have hd : 0 < δ := lt_min (by positivity) (by norm_num)
  have hdε : δ < ε := (min_le_left _ _).trans_lt (by linarith)
  have hd1 : 0 ≤ 1-δ := by linarith [show δ ≤ 1/2 from min_le_right _ _]
  have heps : dist (-δ) (0:ℝ) < ε := by simpa [Real.dist_eq,abs_of_pos hd] using hdε
  have hkeep := hball heps
  let f := move p q (-δ)
  let B := cloud A p q (-δ)
  have hf₁ : f p = p := fixed _ (Or.inl rfl)
  have hf₂ : f q = q := fixed _ (Or.inr rfl)
  have hinj : Set.InjOn f (A : Set E) := by
    intro x hx y hy h
    by_contra hne
    have hb := hkeep x hx y hy hne
    change 1 ≤ dist (f x) (f y) at hb
    rw [h,dist_self] at hb
    linarith
  have hdiam : diam (B : Set E) ≤ (1-δ)*D+δ := by
    apply diam_le_of_forall_dist_le (add_nonneg (mul_nonneg hd1 (by dsimp [D]; exact diam_nonneg)) hd.le)
    intro x hx y hy
    obtain ⟨a,ha,rfl⟩ := mem_cloud.mp hx
    obtain ⟨b,hb,rfl⟩ := mem_cloud.mp hy
    have hsub : f a-f b = (1-δ) • (a-b) + δ • (base p q a-base p q b) := by dsimp [f,move]; module
    change dist (f a) (f b) ≤ _
    rw [dist_eq_norm,hsub]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul,norm_smul,Real.norm_of_nonneg hd1,Real.norm_of_nonneg hd.le,
      ← dist_eq_norm, ← dist_eq_norm]
    have h₁ : dist a b ≤ D := dist_le_diam_of_mem A.finite_toSet.isBounded ha hb
    have h₂ := base_distance hu a b
    exact add_le_add (mul_le_mul_of_nonneg_left h₁ hd1)
      (by simpa using mul_le_mul_of_nonneg_left h₂ hd.le)
  refine ⟨B,Finset.card_image_of_injOn hinj,⟨?_,?_⟩,?_⟩
  · intro x hx y hy hne
    obtain ⟨a,ha,rfl⟩ := mem_cloud.mp hx
    obtain ⟨b,hb,rfl⟩ := mem_cloud.mp hy
    exact hkeep a ha b hb (fun h => hne (congrArg f h))
  · exact ⟨p,mem_cloud.mpr ⟨p,hp,hf₁⟩,q,mem_cloud.mpr ⟨q,hq,hf₂⟩,hu⟩
  · have hpos := mul_pos hd (sub_pos.mpr hD)
    change diam (B : Set E) < D
    nlinarith only [hdiam,hpos]

/-- At any cardinality with an unrestricted optimizer and at least three
sites, the spectrum of diameters of one-edge configurations is the open ray
strictly above the optimizing diameter. -/
theorem spectrum {A : Finset E} (hA : admissible A) (hN : 3 ≤ A.card)
    (hmin : IsMinOn (fun B : Finset E => diam (B : Set E))
      {B : Finset E | B.card = A.card ∧ admissible B} A) {d : ℝ} :
    (∃ B : Finset E, B.card = A.card ∧ (∃ p q, oneEdge B p q) ∧ diam (B : Set E) = d) ↔
      diam (A : Set E) < d := by
  constructor
  · rintro ⟨B,hcard,⟨p,q,h⟩,rfl⟩
    obtain ⟨C,hC,hCad,hlt⟩ := contract_oneEdge h (by omega)
    have hc : C ∈ {X : Finset E | X.card = A.card ∧ admissible X} := ⟨hC.trans hcard,hCad⟩
    exact (hmin hc).trans_lt hlt
  · intro h
    obtain ⟨hs,p,hp,q,hq,hu⟩ := hA
    obtain ⟨B,hB,hEdge,hd⟩ := realize_larger hp hq hu hs hN h
    exact ⟨B,hB,⟨p,q,hEdge⟩,hd⟩

#print axioms spectrum

end W57.OneContactSpectrum
