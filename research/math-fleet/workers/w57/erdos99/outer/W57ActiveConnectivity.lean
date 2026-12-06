import Mathlib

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

/-- Maximize a bounded natural-valued statistic over any nonempty admissible class. -/
theorem exists_max_choice {α : Type*} (P : α → Prop) (f : α → ℕ) (N : ℕ)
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
