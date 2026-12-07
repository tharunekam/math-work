import Mathlib

namespace Erdos132.CircleFourMeasurements
open Finset
open scoped Classical

/-- Three successive two-circle choices give at most eight inputs.
The maps are evaluated on any finite set; all normalized values
together distinguish the original input. -/
theorem eight_choices {α β γ δ : Type*} [DecidableEq β] [DecidableEq γ] [DecidableEq δ]
    (T : Finset α) (f : α→β) (g : α→γ) (h : α→δ)
    (first : (T.image f).card≤2)
    (second : ∀Y⊆T,∀u, (∀e∈Y,f e=u) → (Y.image g).card≤2)
    (third : ∀Y⊆T,∀u v, (∀e∈Y,f e=u) → (∀e∈Y,g e=v) → (Y.image h).card≤2)
    (inj : ∀a∈T,∀b∈T,f a=f b → g a=g b → h a=h b → a=b) : T.card≤8 := by
  classical
  let B (u : β) := T.filter (fun e => f e=u)
  have bsub (u : β) : B u⊆T := filter_subset _ _
  have bedge (u : β) (e : α) (he : e∈B u) : f e=u := (mem_filter.mp he).2
  let C (u : β) (v : γ) := (B u).filter (fun e => g e=v)
  have csub (u : β) (v : γ) : C u v⊆T := (filter_subset _ _).trans (bsub u)
  have bfixed (u : β) (v : γ) (e : α) (he : e∈C u v) : f e=u :=
    bedge u e (mem_filter.mp he).1
  have cfixed (u : β) (v : γ) (e : α) (he : e∈C u v) : g e=v := (mem_filter.mp he).2
  have endcap (u : β) (v : γ) : (C u v).card≤2 := by
    apply le_trans _ (third _ (csub u v) u v (bfixed u v) (cfixed u v))
    apply card_le_card_of_injOn h (fun _ he => mem_image_of_mem h he)
    intro a ha b hb eq
    exact inj a (csub _ _ ha) b (csub _ _ hb) ((bfixed u v a ha).trans (bfixed u v b hb).symm)
      ((cfixed u v a ha).trans (cfixed u v b hb).symm) eq
  have midcap (u : β) : (B u).card≤4 := by
    have scale := card_le_mul_card_image_of_maps_to
      (fun e he => mem_image_of_mem g (show e∈B u from he)) 2 (fun v _ => endcap u v)
    exact scale.trans (Nat.mul_le_mul_left 2 (second _ (bsub u) u (bedge u)))
  have top := card_le_mul_card_image_of_maps_to
    (fun e he => mem_image_of_mem f (show e∈T from he)) 4 (fun u _ => midcap u)
  exact top.trans (Nat.mul_le_mul_left 4 first)

/-- The Euclidean two-circle intersection theorem specialized to the
usual complex plane. The radii can be zero. -/
theorem two_ranges (Y : Finset ℂ) (a b : ℂ) (ab : a≠b) (x y : ℝ)
    (facts : ∀p∈Y,dist p a=x ∧ dist p b=y) : Y.card≤2 := by
  classical
  by_contra! many
  obtain ⟨p,q,z,hp,hq,hz,pq,pz,qz⟩ := two_lt_card_iff.mp many
  have dim : Module.finrank ℝ ℂ=2 := by simp
  exact (EuclideanGeometry.eq_of_dist_eq_of_dist_eq_of_finrank_eq_two
    (V:=ℂ) dim ab pq (facts p hp).1 (facts q hq).1 (facts z hz).1
      (facts p hp).2 (facts q hq).2 (facts z hz).2).elim (Ne.symm pz) (Ne.symm qz)

/-- Three coordinates record the pin, the outsider, and the first
cyclic site. The following site is a supplied function of the first. -/
abbrev Sample := ℂ × ℂ × ℂ

theorem normalized_fibre (T : Finset Sample) (next : ℂ→ℂ) (r : ℝ) (rp : 0<r)
    (old₁ old₂ ext₁ ext₂ : ℝ)
    (sites : ∀e∈T,‖e.1‖=r ∧ ‖e.2.2‖=r ∧ ‖next e.2.2‖=r ∧
      next e.2.2≠e.2.2 ∧ e.2.1≠0)
    (separate : ∀e∈T,∀t∈T,‖e.2.1‖=‖t.2.1‖ → e.2.1=t.2.1)
    (measure : ∀e∈T,dist e.1 e.2.2=old₁ ∧ dist (next e.2.2) e.1=old₂ ∧
      dist e.2.1 e.2.2=ext₁ ∧ dist e.2.1 (next e.2.2)=ext₂) : T.card≤8 := by
  classical
  let f (e : Sample) := e.1/e.2.2
  let g (e : Sample) := next e.2.2/e.2.2
  let h (e : Sample) := e.2.1/e.2.2
  have base {e : Sample} (he : e∈T) : e.2.2≠0 := by
    intro eq
    have radius := (sites e he).2.1
    rw [eq,norm_zero] at radius
    linarith
  have scale (x y a : ℂ) (ha : ‖a‖=r) : dist (x/a) (y/a)=dist x y/r := by
    simp only [dist_eq_norm,←sub_div,norm_div,ha]
  have fixed {e : Sample} (he : e∈T) : ‖f e‖=1 ∧ ‖g e‖=1 := by
    simp [f,g,norm_div,(sites e he).1,(sites e he).2.1,(sites e he).2.2.1,rp.ne']
  have levels {e : Sample} (he : e∈T) : dist (f e) 1=old₁/r ∧ dist (g e) (f e)=old₂/r ∧
      dist (h e) 1=ext₁/r ∧ dist (h e) (g e)=ext₂/r := by
    obtain ⟨one,two,three,four⟩ := measure e he
    have same : e.2.2/e.2.2=1 := div_self (base he)
    refine ⟨?_,?_,?_,?_⟩
    · simpa only [f,same,one] using scale e.1 e.2.2 e.2.2 (sites e he).2.1
    · simpa only [g,f,two] using scale (next e.2.2) e.1 e.2.2 (sites e he).2.1
    · simpa only [h,same,three] using scale e.2.1 e.2.2 e.2.2 (sites e he).2.1
    · simpa only [h,g,four] using scale e.2.1 (next e.2.2) e.2.2 (sites e he).2.1
  apply eight_choices T f g h
  · apply two_ranges _ 0 1 zero_ne_one 1 (old₁/r)
    intro x hx
    obtain ⟨e,he,rfl⟩ := mem_image.mp hx
    exact ⟨(dist_zero_right _).trans (fixed he).1,(levels he).1⟩
  · intro Y included u same
    by_cases ne : Y.Nonempty
    · obtain ⟨a,ha⟩ := ne
      have unit : ‖u‖=1 := (congrArg norm (same a ha)).symm.trans (fixed (included ha)).1
      have nonzero : (0:ℂ)≠u := by
        intro eq
        rw [←eq,norm_zero] at unit
        norm_num at unit
      apply two_ranges _ 0 u nonzero 1 (old₂/r)
      intro x hx
      obtain ⟨e,he,rfl⟩ := mem_image.mp hx
      exact ⟨(dist_zero_right _).trans (fixed (included he)).2,
        (same e he) ▸ (levels (included he)).2.1⟩
    · rw [not_nonempty_iff_eq_empty.mp ne]
      simp
  · intro Y included u v _ common
    by_cases ne : Y.Nonempty
    · obtain ⟨a,ha⟩ := ne
      have different : (1:ℂ)≠v := by
        intro eq
        have normalized : next a.2.2/a.2.2=1 := (common a ha).trans eq.symm
        have impossible : next a.2.2=a.2.2 := by
          calc
            _=(next a.2.2/a.2.2)*a.2.2 := (div_mul_cancel₀ _ (base (included ha))).symm
            _=_ := by rw [normalized,one_mul]
        exact (sites a (included ha)).2.2.2.1 impossible
      apply two_ranges _ 1 v different (ext₁/r) (ext₂/r)
      intro x hx
      obtain ⟨e,he,rfl⟩ := mem_image.mp hx
      exact ⟨(levels (included he)).2.2.1,(common e he) ▸ (levels (included he)).2.2.2⟩
    · rw [not_nonempty_iff_eq_empty.mp ne]
      simp
  · intro e he t ht fEq _ hEq
    have sameNorm : ‖e.2.1‖/r=‖t.2.1‖/r := by
      simpa only [h,norm_div,(sites e he).2.1,(sites t ht).2.1] using congrArg norm hEq
    have norms : ‖e.2.1‖=‖t.2.1‖ := by
      have scaled := congrArg (fun x : ℝ => x*r) sameNorm
      simpa only [div_mul_cancel₀ _ rp.ne'] using scaled
    have qEq := separate e he t ht norms
    have eql : e.2.1*t.2.2=t.2.1*e.2.2 := (div_eq_div_iff (base he) (base ht)).mp hEq
    rw [←qEq] at eql
    have bEq : e.2.2=t.2.2 := (mul_left_cancel₀ (sites e he).2.2.2.2 eql).symm
    have pEq : e.1=t.1 := by
      have a := (div_eq_div_iff (base he) (base ht)).mp fEq
      rw [←bEq] at a
      exact mul_right_cancel₀ (base he) a
    exact Prod.ext pEq (Prod.ext qEq bEq)

end Erdos132.CircleFourMeasurements
#print axioms Erdos132.CircleFourMeasurements.eight_choices
#print axioms Erdos132.CircleFourMeasurements.two_ranges
#print axioms Erdos132.CircleFourMeasurements.normalized_fibre
