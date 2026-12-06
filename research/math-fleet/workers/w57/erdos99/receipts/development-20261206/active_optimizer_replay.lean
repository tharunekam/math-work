import Mathlib
/- Diagnostic with canonical expanded point binders and original upstream helper proofs. -/
open Set Metric EuclideanGeometry Filter
open scoped Classical Real BigOperators
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
namespace Erdos99
def HasMinDist1 (A : Finset ℝ²) : Prop :=
  (∀ p ∈ A, ∀ q ∈ A, p ≠ q → dist p q ≥ 1) ∧
  (∃ p ∈ A, ∃ q ∈ A, dist p q = 1)
end Erdos99
namespace E99.ContactMinimal
lemma one_le_diam {A : Finset ℝ²} (hA : Erdos99.HasMinDist1 A) :
    1 ≤ diam (A : Set ℝ²) := by
  obtain ⟨p, hp, q, hq, hpq⟩ := hA.2
  have h := dist_le_diam_of_mem A.finite_toSet.isBounded hp hq
  linarith
lemma minimizer_of_sep_of_diam_le {A B : Finset ℝ²}
    (hA : Erdos99.HasMinDist1 A)
    (hmin : IsMinOn (fun C : Finset ℝ² => diam (C : Set ℝ²))
      {C : Finset ℝ² | C.card = A.card ∧ Erdos99.HasMinDist1 C} A)
    (hcard : B.card = A.card)
    (hsep : ∀ p ∈ B, ∀ q ∈ B, p ≠ q → 1 ≤ dist p q)
    (hdiam : diam (B : Set ℝ²) ≤ diam (A : Set ℝ²)) :
    Erdos99.HasMinDist1 B ∧ diam (B : Set ℝ²) = diam (A : Set ℝ²) := by
  have hD : 1 ≤ diam (A : Set ℝ²) := one_le_diam hA
  obtain ⟨p0, hp0, q0, hq0, hpq0⟩ := hA.2
  have hne0 : p0 ≠ q0 := by
    intro h
    rw [h, dist_self] at hpq0
    norm_num at hpq0
  have hcardB : 1 < B.card := by
    rw [hcard]
    exact Finset.one_lt_card.mpr ⟨p0, hp0, q0, hq0, hne0⟩
  obtain ⟨x0, hx0, y0, hy0, hxy0⟩ := Finset.one_lt_card.mp hcardB
  have hpair : ((B ×ˢ B).filter (fun z => z.1 ≠ z.2)).Nonempty :=
    ⟨(x0, y0), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx0, hy0⟩, hxy0⟩⟩
  obtain ⟨z, hz, hzmin⟩ := Finset.exists_min_image ((B ×ˢ B).filter (fun z => z.1 ≠ z.2))
    (fun w => dist w.1 w.2) hpair
  have hz_mem := Finset.mem_filter.mp hz
  have hz1 : z.1 ∈ B := (Finset.mem_product.mp hz_mem.1).1
  have hz2 : z.2 ∈ B := (Finset.mem_product.mp hz_mem.1).2
  have hzne : z.1 ≠ z.2 := hz_mem.2
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = dist z.1 z.2 := ⟨_, rfl⟩
  have hm1 : 1 ≤ m := by
    rw [hm]
    exact hsep z.1 hz1 z.2 hz2 hzne
  have hm0 : 0 < m := lt_of_lt_of_le zero_lt_one hm1
  have hmi : 0 ≤ m⁻¹ := inv_nonneg.mpr hm0.le
  have hmle : ∀ x ∈ B, ∀ y ∈ B, x ≠ y → m ≤ dist x y := by
    intro x hx y hy hxy
    rw [hm]
    exact hzmin (x, y) (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx, hy⟩, hxy⟩)
  have hds : ∀ x y : ℝ², dist (m⁻¹ • x) (m⁻¹ • y) = m⁻¹ * dist x y := by
    intro x y
    rw [dist_smul₀, Real.norm_of_nonneg hmi]
  have hinj : Set.InjOn (fun x : ℝ² => m⁻¹ • x) B := by
    intro x _ y _ hxy
    exact smul_right_injective ℝ² (inv_ne_zero hm0.ne') hxy
  have hB'card : (B.image (fun x : ℝ² => m⁻¹ • x)).card = A.card := by
    rw [Finset.card_image_of_injOn hinj, hcard]
  have hB'sep : ∀ u ∈ B.image (fun x : ℝ² => m⁻¹ • x),
      ∀ w ∈ B.image (fun x : ℝ² => m⁻¹ • x), u ≠ w → dist u w ≥ 1 := by
    intro u hu w hw huw
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hw
    have hxy : x ≠ y := fun h => huw (by rw [h])
    have hle : m ≤ dist x y := hmle x hx y hy hxy
    show 1 ≤ dist (m⁻¹ • x) (m⁻¹ • y)
    rw [hds]
    calc (1 : ℝ) = m⁻¹ * m := (inv_mul_cancel₀ hm0.ne').symm
      _ ≤ m⁻¹ * dist x y := mul_le_mul_of_nonneg_left hle hmi
  have hB'unit : ∃ u ∈ B.image (fun x : ℝ² => m⁻¹ • x),
      ∃ w ∈ B.image (fun x : ℝ² => m⁻¹ • x), dist u w = 1 := by
    refine ⟨m⁻¹ • z.1, Finset.mem_image_of_mem (fun x : ℝ² => m⁻¹ • x) hz1,
      m⁻¹ • z.2, Finset.mem_image_of_mem (fun x : ℝ² => m⁻¹ • x) hz2, ?_⟩
    rw [hds, ← hm]
    exact inv_mul_cancel₀ hm0.ne'
  have hB'mem : B.image (fun x : ℝ² => m⁻¹ • x) ∈
      {C : Finset ℝ² | C.card = A.card ∧ Erdos99.HasMinDist1 C} :=
    ⟨hB'card, hB'sep, hB'unit⟩
  have h1 : diam (A : Set ℝ²) ≤
      diam ((B.image (fun x : ℝ² => m⁻¹ • x) : Finset ℝ²) : Set ℝ²) := hmin hB'mem
  have h2 : diam ((B.image (fun x : ℝ² => m⁻¹ • x) : Finset ℝ²) : Set ℝ²) ≤
      m⁻¹ * diam (B : Set ℝ²) := by
    refine diam_le_of_forall_dist_le (mul_nonneg hmi diam_nonneg) ?_
    intro u hu w hw
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hu)
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hw)
    show dist (m⁻¹ • x) (m⁻¹ • y) ≤ m⁻¹ * diam (B : Set ℝ²)
    rw [hds]
    exact mul_le_mul_of_nonneg_left
      (dist_le_diam_of_mem B.finite_toSet.isBounded hx hy) hmi
  have h3 : m * diam (A : Set ℝ²) ≤ diam (B : Set ℝ²) := by
    have h := mul_le_mul_of_nonneg_left (h1.trans h2) hm0.le
    rwa [← mul_assoc, mul_inv_cancel₀ hm0.ne', one_mul] at h
  have hm_le : m ≤ 1 := by
    by_contra hgt
    have hgt' : 1 < m := not_le.mp hgt
    nlinarith [mul_nonneg (sub_nonneg.mpr hgt'.le) (sub_nonneg.mpr hD)]
  have hm_eq : m = 1 := le_antisymm hm_le hm1
  refine ⟨⟨fun p hp q hq hpq => hsep p hp q hq hpq, z.1, hz1, z.2, hz2, ?_⟩,
    le_antisymm hdiam ?_⟩
  · rw [← hm, hm_eq]
  · rw [hm_eq, one_mul] at h3
    exact h3
end E99.ContactMinimal
/-! Active distance constraints of a lexicographically contact-maximal planar packing. -/

open Set Metric
open scoped Classical

namespace W57.ActiveConnectivity

variable {ι : Type*} [Fintype ι]

def Feasible (P : ι → ℂ) (D : ℝ) : Prop :=
  ∀ i j, i ≠ j → 1 ≤ dist (P i) (P j) ∧ dist (P i) (P j) ≤ D

def Active (P : ι → ℂ) (D : ℝ) (i j : ι) : Prop :=
  dist (P i) (P j) = 1 ∨ dist (P i) (P j) = D

noncomputable def pairsAt (P : ι → ℂ) (d : ℝ) : Finset (ι × ι) :=
  Finset.univ.filter fun e => e.1 ≠ e.2 ∧ dist (P e.1) (P e.2) = d

/-- Ordered and unordered distance-pair counts have the same maximizers. -/
def Maximal (P : ι → ℂ) (D : ℝ) : Prop :=
  Feasible P D ∧ ∀ Q : ι → ℂ, Feasible Q D →
    (pairsAt Q 1).card ≤ (pairsAt P 1).card ∧
    ((pairsAt Q 1).card = (pairsAt P 1).card → (pairsAt Q D).card ≤ (pairsAt P D).card)

private theorem exists_max_choice {α : Type*} (P : α → Prop) (f : α → ℕ) (N : ℕ)
    (hex : ∃ a, P a) (hb : ∀ a, P a → f a ≤ N) :
    ∃ a, P a ∧ ∀ b, P b → f b ≤ f a := by
  classical
  let R := (Finset.range (N+1)).filter (fun t => ∃ a, P a ∧ f a = t)
  have hmem (a : α) (ha : P a) : f a ∈ R :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hb a ha)),a,ha,rfl⟩
  obtain ⟨a,ha⟩ := hex
  have hR : R.Nonempty := ⟨f a,hmem a ha⟩
  obtain ⟨b,hb',he⟩ := (Finset.mem_filter.mp (R.max'_mem hR)).2
  exact ⟨b,hb',fun c hc => he ▸ R.le_max' (f c) (hmem c hc)⟩

/-- Lexicographic maximizers exist as soon as there is a feasible labeled packing. -/
theorem exists_maximal {D : ℝ} (h : ∃ P : ι → ℂ, Feasible P D) :
    ∃ P : ι → ℂ, Maximal P D := by
  classical
  have bound (P : ι → ℂ) (d : ℝ) : (pairsAt P d).card ≤ Fintype.card (ι × ι) :=
    Finset.card_le_univ _
  obtain ⟨P,hP,hunit⟩ := exists_max_choice (fun P : ι → ℂ => Feasible P D)
    (fun P => (pairsAt P 1).card) _ h (fun P _ => bound P 1)
  let C (Q : ι → ℂ) := Feasible Q D ∧ (pairsAt Q 1).card = (pairsAt P 1).card
  obtain ⟨W,hW,hdiam⟩ := exists_max_choice C (fun Q => (pairsAt Q D).card) _
    ⟨P,hP,rfl⟩ (fun Q _ => bound Q D)
  refine ⟨W,hW.1,fun Q hQ => ⟨(hunit Q hQ).trans_eq hW.2.symm,?_⟩⟩
  exact fun he => hdiam Q ⟨hQ,he.trans hW.2⟩

private theorem feasible_no_gain {P Q : ι → ℂ} {D : ℝ} (hM : Maximal P D) (hQ : Feasible Q D)
    (hfix : ∀ i j, i ≠ j → Active P D i j → dist (Q i) (Q j) = dist (P i) (P j))
    {i j : ι} (hne : i ≠ j) (hact : Active Q D i j) : Active P D i j := by
  classical
  have hmem (F : ι → ℂ) (d : ℝ) (e : ι × ι) :
      e ∈ pairsAt F d ↔ e.1 ≠ e.2 ∧ dist (F e.1) (F e.2) = d := by simp [pairsAt]
  have hsub (d : ℝ) (hd : d = 1 ∨ d = D) : pairsAt P d ⊆ pairsAt Q d := by
    intro e he
    obtain ⟨hn,hp⟩ := (hmem _ _ _).mp he
    have hactive : Active P D e.1 e.2 := hd.elim (fun h => Or.inl (hp.trans h)) (fun h => Or.inr (hp.trans h))
    exact (hmem _ _ _).mpr ⟨hn,(hfix _ _ hn hactive).trans hp⟩
  obtain ⟨h₁,h₂⟩ := hM.2 Q hQ
  have hu := Finset.eq_of_subset_of_card_le (hsub 1 (Or.inl rfl)) h₁
  have hdiam := Finset.eq_of_subset_of_card_le (hsub D (Or.inr rfl)) (h₂ (congrArg Finset.card hu).symm)
  rcases hact with h | h
  · exact Or.inl ((hmem P 1 (i,j)).mp (hu.symm ▸ (hmem Q 1 (i,j)).mpr ⟨hne,h⟩)).2
  · exact Or.inr ((hmem P D (i,j)).mp (hdiam.symm ▸ (hmem Q D (i,j)).mpr ⟨hne,h⟩)).2

/-- Any connected family of bar-framework realizations through a maximal packing stays
feasible. Reaching an infeasible parameter would force a new active pair at a feasible
parameter, while retaining every original pair. -/
theorem motion_feasible {T : Type*} [TopologicalSpace T] [PreconnectedSpace T]
    {P : ι → ℂ} {D : ℝ} (hM : Maximal P D) (F : T → ι → ℂ) (a : T) (ha : F a = P)
    (hcont : ∀ i, Continuous fun t => F t i)
    (hfix : ∀ t i j, i ≠ j → Active P D i j → dist (F t i) (F t j) = dist (P i) (P j)) :
    ∀ t, Feasible (F t) D := by
  classical
  let J := {e : ι × ι // e.1 ≠ e.2 ∧ ¬ Active P D e.1 e.2}
  let d (e : J) (t : T) := dist (F t e.val.1) (F t e.val.2)
  let C : Set T := ⋂ e : J, {t | 1 ≤ d e t ∧ d e t ≤ D}
  let U : Set T := ⋂ e : J, {t | 1 < d e t ∧ d e t < D}
  have hc (e : J) : Continuous (d e) := (hcont _).dist (hcont _)
  have hclosed : IsClosed C := isClosed_iInter fun e =>
    (isClosed_le continuous_const (hc e)).inter (isClosed_le (hc e) continuous_const)
  have hopen : IsOpen U := by
    apply isOpen_iInter_of_finite
    intro e
    change IsOpen ({t : T | (1 : ℝ) < d e t} ∩ {t : T | d e t < D})
    exact (isOpen_lt (continuous_const : Continuous (fun _ : T => (1 : ℝ))) (hc e)).inter
      (isOpen_lt (hc e) (continuous_const : Continuous (fun _ : T => D)))
  have hiff (t : T) : t ∈ C ↔ Feasible (F t) D := by
    constructor
    · intro ht i j hij
      by_cases he : Active P D i j
      · rw [hfix t i j hij he]
        exact hM.1 i j hij
      · exact mem_iInter.mp ht (⟨(i,j),hij,he⟩ : J)
    · intro ht
      exact mem_iInter.mpr fun e => ht _ _ e.property.1
  have hCU : C = U := by
    apply Set.Subset.antisymm
    · intro t ht
      apply mem_iInter.mpr
      intro e
      have hw := (hiff t).mp ht
      have hh := hw _ _ e.property.1
      have hn : ¬ Active (F t) D e.val.1 e.val.2 := fun h =>
        e.property.2 (feasible_no_gain hM hw (hfix t) e.property.1 h)
      exact ⟨lt_of_le_of_ne hh.1 (fun h => hn (Or.inl h.symm)),
        lt_of_le_of_ne hh.2 (fun h => hn (Or.inr h))⟩
    · intro t ht
      exact mem_iInter.mpr fun e => ⟨(mem_iInter.mp ht e).1.le,(mem_iInter.mp ht e).2.le⟩
  have hclopen : IsClopen C := ⟨hclosed,hCU ▸ hopen⟩
  have hC : C = Set.univ := hclopen.eq_univ ⟨a,(hiff a).mpr (ha ▸ hM.1)⟩
  intro t
  exact (hiff t).mp (hC ▸ Set.mem_univ t)

/-- The active graph has an edge over every nontrivial cut. -/
theorem edge_across_cut {P : ι → ℂ} {D : ℝ} (hM : Maximal P D) (S : Finset ι)
    {u w : ι} (hu : u ∈ S) (hw : w ∉ S) :
    ∃ i ∈ S, ∃ j ∉ S, Active P D i j := by
  classical
  by_contra h
  have hcross (i : ι) (hi : i ∈ S) (j : ι) (hj : j ∉ S) : ¬ Active P D i j :=
    fun he => h ⟨i,hi,j,hj,he⟩
  let F (c : ℂ) (i : ι) := if i ∈ S then P i + c else P i
  have hzero : F 0 = P := by funext i; simp [F]
  have hcont (i : ι) : Continuous fun c => F c i := by
    by_cases hi : i ∈ S <;> simp [F,hi] <;> fun_prop
  have hfix (c : ℂ) (i j : ι) (_ : i ≠ j) (he : Active P D i j) :
      dist (F c i) (F c j) = dist (P i) (P j) := by
    by_cases hi : i ∈ S <;> by_cases hj : j ∈ S
    · simp [F,hi,hj]
    · exact (hcross i hi j hj he).elim
    · exact (hcross j hj i hi (by simpa only [Active,dist_comm (P j) (P i)] using he)).elim
    · simp [F,hi,hj]
  have hall := motion_feasible hM F 0 hzero hcont hfix (P w - P u)
  have hs := (hall u w (fun he => hw (he ▸ hu))).1
  have heq : F (P w - P u) u = F (P w - P u) w := by simp [F,hu,hw]
  rw [heq,dist_self] at hs
  linarith

private theorem incompatible_radii {a b : ℂ} {D : ℝ} (hD : 1 ≤ D)
    (ha : ‖a‖ = 1 ∨ ‖a‖ = D) (hb : ‖b‖ = 1 ∨ ‖b‖ = D)
    (hall : ∀ z : ℂ, ‖z‖ = 1 → 1 ≤ ‖z*a-b‖ ∧ ‖z*a-b‖ ≤ D) : False := by
  have ha0 : 0 < ‖a‖ := by rcases ha with h | h <;> linarith
  have hb0 : 0 < ‖b‖ := by rcases hb with h | h <;> linarith
  let ξ : ℂ := b / (‖b‖ : ℂ)
  have hnξ : ‖ξ‖ = 1 := by
    simp [ξ,norm_div,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg b),hb0.ne']
  have hξb : ξ * (‖b‖ : ℂ) = b := div_mul_cancel₀ _ (by exact_mod_cast hb0.ne')
  let z : ℂ := ξ * (‖a‖ : ℂ) / a
  have hnz : ‖z‖ = 1 := by
    simp [z,norm_div,norm_mul,hnξ,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg a),ha0.ne']
  have hza : z*a = ξ*(‖a‖ : ℂ) := div_mul_cancel₀ _ (norm_pos_iff.mp ha0)
  have hfar := (hall (-z) (by simpa only [norm_neg] using hnz)).2
  have he : -z*a-b = -(ξ*((‖a‖+‖b‖ : ℝ) : ℂ)) := by
    calc
      -z*a-b = -(ξ*(‖a‖:ℂ)) - ξ*(‖b‖:ℂ) := by rw [neg_mul,hza,hξb]
      _ = _ := by push_cast; ring
  rw [he,norm_neg,norm_mul,hnξ,one_mul,Complex.norm_real,
    Real.norm_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))] at hfar
  rcases ha with ha | ha
  · rcases hb with hb | hb
    · have heq : z*a = b := calc
        z*a = ξ*(‖b‖:ℂ) := by rw [hza,ha,hb]
        _ = b := hξb
      have hnear := (hall z hnz).1
      rw [heq,sub_self,norm_zero] at hnear
      linarith
    · linarith
  · linarith

set_option maxHeartbeats 1000000 in
/-- After deleting v, every nontrivial partition of the remaining vertices has a
crossing active edge. Together with edge_across_cut this is two-vertex connectivity. -/
theorem edge_across_cut_avoiding {P : ι → ℂ} {D : ℝ} (hM : Maximal P D) (S : Finset ι)
    {v u w : ι} (hv : v ∉ S) (hu : u ∈ S) (hw : w ∉ S) (hwv : w ≠ v) :
    ∃ i ∈ S, ∃ j ∉ S, j ≠ v ∧ Active P D i j := by
  classical
  by_contra h
  have hcross (i : ι) (hi : i ∈ S) (j : ι) (hj : j ∉ S) (hjv : j ≠ v) : ¬ Active P D i j :=
    fun he => h ⟨i,hi,j,hj,hjv,he⟩
  have hsym {i j : ι} (he : Active P D i j) : Active P D j i := by
    simpa only [Active,dist_comm (P j) (P i)] using he
  obtain ⟨i,hi,z,hz,hiz⟩ := edge_across_cut hM S hu hv
  have hzv : z = v := by by_contra hn; exact hcross i hi z hz hn hiz
  subst z
  let T := Finset.univ.filter (fun j : ι => j ∉ S ∧ j ≠ v)
  have hT (j : ι) : j ∈ T ↔ j ∉ S ∧ j ≠ v := by simp [T]
  have hvT : v ∉ T := fun he => ((hT v).mp he).2 rfl
  obtain ⟨j,hjT,z,hzT,hjz⟩ := edge_across_cut hM T ((hT w).mpr ⟨hw,hwv⟩) hvT
  obtain ⟨hj,hjv⟩ := (hT j).mp hjT
  have hzv : z = v := by
    by_contra hn
    have hz : z ∈ S := by by_contra hz; exact hzT ((hT z).mpr ⟨hz,hn⟩)
    exact hcross z hz j hj hjv (hsym hjz)
  subst z
  let phase (t : ℝ) := Complex.exp ((t:ℂ)*Complex.I)
  let turn (t : ℝ) (x : ℂ) := phase t*(x-P v) + P v
  let F (t : ℝ) (k : ι) := if k ∈ S then turn t (P k) else P k
  have hzero : F 0 = P := by funext k; by_cases hk : k ∈ S <;> simp [F,turn,phase,hk]
  have hcont (k : ι) : Continuous fun t => F t k := by
    by_cases hk : k ∈ S
    · simp only [F,if_pos hk,turn,phase]
      fun_prop
    · simp only [F,if_neg hk]
      fun_prop
  have hcenter (t : ℝ) : turn t (P v) = P v := by simp [turn]
  have hiso (t : ℝ) (x y : ℂ) : dist (turn t x) (turn t y) = dist x y := by
    rw [dist_eq_norm,dist_eq_norm,show turn t x - turn t y = phase t*(x-y) by dsimp [turn]; ring,
      norm_mul,show ‖phase t‖ = 1 from Complex.norm_exp_ofReal_mul_I _,one_mul]
  have hfix (t : ℝ) (l m : ι) (_ : l ≠ m) (he : Active P D l m) :
      dist (F t l) (F t m) = dist (P l) (P m) := by
    by_cases hl : l ∈ S <;> by_cases hm : m ∈ S
    · simpa only [F,if_pos hl,if_pos hm] using hiso t (P l) (P m)
    · have hmv : m = v := by by_contra hn; exact hcross l hl m hm hn he
      subst m
      simpa only [F,if_pos hl,if_neg hv,hcenter] using hiso t (P l) (P v)
    · have hlv : l = v := by by_contra hn; exact hcross m hm l hl hn (hsym he)
      subst l
      simpa only [F,if_neg hv,if_pos hm,hcenter] using hiso t (P v) (P m)
    · simp [F,hl,hm]
  have hij : i ≠ j := fun he => hj (he ▸ hi)
  have hD := (hM.1 i j hij).1.trans (hM.1 i j hij).2
  apply incompatible_radii (a := P i-P v) (b := P j-P v) hD
    (by simpa only [Active,dist_eq_norm] using hiz) (by simpa only [Active,dist_eq_norm] using hjz)
  intro z hnz
  have hz : phase z.arg = z := by simpa only [hnz,Complex.ofReal_one,one_mul,phase] using
    Complex.norm_mul_exp_arg_mul_I z
  have h := motion_feasible hM F 0 hzero hcont hfix z.arg i j hij
  have he : dist (F z.arg i) (F z.arg j) = ‖z*(P i-P v)-(P j-P v)‖ := by
    simp only [F,if_pos hi,if_neg hj,turn,hz,dist_eq_norm]
    congr 1
    ring
  rwa [he] at h

#print axioms exists_maximal
#print axioms motion_feasible
#print axioms edge_across_cut
#print axioms edge_across_cut_avoiding
end W57.ActiveConnectivity
/-! The active-graph connectivity conclusion for the canonical Erdős 99 optimizer. -/

open Set Metric EuclideanGeometry
open scoped Classical

namespace W57.ActiveConnectivity

/-- A plane point set meets every nontrivial cut with a unit or diameter edge, and
still does so when one chosen vertex is deleted. These cuts use the actual positions. -/
def ConnectedAfterOneDeletion (B : Finset ℝ²) (D : ℝ) : Prop :=
  (∀ S : Finset ℝ², ∀ u ∈ B, u ∈ S → ∀ w ∈ B, w ∉ S →
    ∃ i ∈ B, i ∈ S ∧ ∃ j ∈ B, j ∉ S ∧ (dist i j = 1 ∨ dist i j = D)) ∧
  (∀ S : Finset ℝ², ∀ v ∈ B, v ∉ S → ∀ u ∈ B, u ∈ S → ∀ w ∈ B, w ∉ S → w ≠ v →
    ∃ i ∈ B, i ∈ S ∧ ∃ j ∈ B, j ∉ S ∧ j ≠ v ∧ (dist i j = 1 ∨ dist i j = D))

set_option maxHeartbeats 1000000 in
/-- From any genuine diameter minimizer, obtain another at the same cardinality and
diameter whose combined unit/diameter graph stays connected after every vertex deletion. -/
theorem exists_canonical_active_optimizer {A : Finset ℝ²} {n : ℕ}
    (hc : A.card = n) (hA : Erdos99.HasMinDist1 A)
    (hmin : IsMinOn (fun C : Finset ℝ² => diam (C : Set ℝ²))
      {C : Finset ℝ² | C.card = n ∧ Erdos99.HasMinDist1 C} A) :
    ∃ B : Finset ℝ², B.card = n ∧ Erdos99.HasMinDist1 B ∧
      IsMinOn (fun C : Finset ℝ² => diam (C : Set ℝ²))
        {C : Finset ℝ² | C.card = n ∧ Erdos99.HasMinDist1 C} B ∧
      diam (B : Set ℝ²) = diam (A : Set ℝ²) ∧
      ConnectedAfterOneDeletion B (diam (B : Set ℝ²)) := by
  classical
  let e := Complex.orthonormalBasisOneI.repr
  let D := diam (A : Set ℝ²)
  have h0 : Feasible (fun i : A => e.symm i.val) D := by
    intro i j hn
    rw [e.symm.dist_map]
    exact ⟨hA.1 _ i.property _ j.property (fun he => hn (Subtype.ext he)),
      dist_le_diam_of_mem A.finite_toSet.isBounded i.property j.property⟩
  obtain ⟨P,hP⟩ := exists_maximal ⟨_,h0⟩
  let Q (i : A) := e (P i)
  have hdist (i j : A) : dist (Q i) (Q j) = dist (P i) (P j) := e.dist_map _ _
  have hinj : Function.Injective Q := by
    intro i j he
    by_contra hn
    have hs := (hP.1 i j hn).1
    rw [← hdist,he,dist_self] at hs
    linarith
  let B := Finset.univ.image Q
  have hBmem (i : A) : Q i ∈ B := Finset.mem_image_of_mem _ (Finset.mem_univ i)
  have hindex {p : ℝ²} (hp : p ∈ B) : ∃ i : A, Q i = p := by
    obtain ⟨i,_,hi⟩ := Finset.mem_image.mp hp
    exact ⟨i,hi⟩
  have hcard : B.card = A.card := by
    simp [B,Finset.card_image_of_injective _ hinj]
  have hsep (p : ℝ²) (hp : p ∈ B) (q : ℝ²) (hq : q ∈ B) (hn : p ≠ q) : 1 ≤ dist p q := by
    obtain ⟨i,rfl⟩ := hindex hp
    obtain ⟨j,rfl⟩ := hindex hq
    rw [hdist]
    exact (hP.1 i j (fun he => hn (congrArg Q he))).1
  have hle : diam (B : Set ℝ²) ≤ D := by
    apply diam_le_of_forall_dist_le diam_nonneg
    intro p hp q hq
    obtain ⟨i,rfl⟩ := hindex hp
    obtain ⟨j,rfl⟩ := hindex hq
    by_cases hn : i = j
    · rw [hn,dist_self]
      exact diam_nonneg
    · exact (hdist i j).le.trans (hP.1 i j hn).2
  have hm : IsMinOn (fun C : Finset ℝ² => diam (C : Set ℝ²))
      {C : Finset ℝ² | C.card = A.card ∧ Erdos99.HasMinDist1 C} A := by
    rwa [hc]
  obtain ⟨hB,heq⟩ := E99.ContactMinimal.minimizer_of_sep_of_diam_le hA hm hcard hsep hle
  refine ⟨B,hcard.trans hc,hB,fun C hC => heq.le.trans (hmin hC),heq,?_⟩
  rw [heq]
  have hedge {i j : A} (h : Active P D i j) :
      dist (Q i) (Q j) = 1 ∨ dist (Q i) (Q j) = D := by rwa [hdist]
  constructor
  · intro S u huB huS w hwB hwS
    obtain ⟨u,rfl⟩ := hindex huB
    obtain ⟨w,rfl⟩ := hindex hwB
    let T := Finset.univ.filter (fun i : A => Q i ∈ S)
    have ht (i : A) : i ∈ T ↔ Q i ∈ S := by simp [T]
    obtain ⟨i,hi,j,hj,he⟩ := edge_across_cut hP T ((ht u).mpr huS) (fun h => hwS ((ht w).mp h))
    exact ⟨Q i,hBmem i,(ht i).mp hi,Q j,hBmem j,fun h => hj ((ht j).mpr h),hedge he⟩
  · intro S v hvB hvS u huB huS w hwB hwS hwv
    obtain ⟨v,rfl⟩ := hindex hvB
    obtain ⟨u,rfl⟩ := hindex huB
    obtain ⟨w,rfl⟩ := hindex hwB
    let T := Finset.univ.filter (fun i : A => Q i ∈ S)
    have ht (i : A) : i ∈ T ↔ Q i ∈ S := by simp [T]
    obtain ⟨i,hi,j,hj,hjv,he⟩ := edge_across_cut_avoiding hP T (fun h => hvS ((ht v).mp h))
      ((ht u).mpr huS) (fun h => hwS ((ht w).mp h)) (fun h => hwv (congrArg Q h))
    exact ⟨Q i,hBmem i,(ht i).mp hi,Q j,hBmem j,fun h => hj ((ht j).mpr h),
      fun h => hjv (hinj h),hedge he⟩

#print axioms exists_canonical_active_optimizer

end W57.ActiveConnectivity
#eval Lean.versionString
