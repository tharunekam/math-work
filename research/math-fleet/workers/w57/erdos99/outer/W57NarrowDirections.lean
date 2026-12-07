import Mathlib

open Relation

namespace W57.NarrowDirections

/-- A weakly connected directed graph with unique incoming edges and an increasing
height is reachable from its least-height site. -/
private theorem from_bottom {ι : Type*} {R : ι → ι → Prop}
    (hin : ∀ {i j k}, R i k → R j k → i=j) (height : ι → ℝ)
    (hinc : ∀ {i j}, R i j → height i < height j) (a : ι)
    (hmin : ∀ i, height a ≤ height i) {j : ι}
    (hw : ReflTransGen (fun x y => R x y ∨ R y x) a j) : ReflTransGen R a j := by
  induction hw with
  | refl => exact .refl
  | @tail x y _ he ih =>
    rcases he with he | he
    · exact ih.tail he
    · rcases ReflTransGen.cases_tail ih with hx | ⟨p,hp,hpx⟩
      · subst x
        exact ((hmin y).not_gt (hinc he)).elim
      · exact hin hpx he ▸ hp

private def dot (x y : ℂ) : ℝ := x.re*y.re+x.im*y.im

private theorem dot_sum_left (a b c : ℂ) : dot (a+b) c=dot a c+dot b c := by
  simp only [dot,Complex.add_re,Complex.add_im]; ring

private theorem dot_sum_right (a b c : ℂ) : dot a (b+c)=dot a b+dot a c := by
  simp only [dot,Complex.add_re,Complex.add_im]; ring

private theorem dist_sq (a b : ℂ) : dist a b^2=(a.re-b.re)^2+(a.im-b.im)^2 := by
  rw [Complex.dist_eq_re_im,Real.sq_sqrt (by positivity)]

private theorem dist_concat (p q r : ℂ) :
    dist p r^2=dist p q^2+dist q r^2+2*dot (q-p) (r-q) := by
  simp only [dist_sq,dot,Complex.sub_re,Complex.sub_im]; ring

private theorem along_paths {ι : Type*} (P : ι → ℂ) {R : ι → ι → Prop}
    (hpos : ∀ {i j k l}, R i j → R k l → 0 ≤ dot (P j-P i) (P l-P k))
    {i j k l : ι} (h₁ : ReflTransGen R i j) (h₂ : ReflTransGen R k l) :
    0 ≤ dot (P j-P i) (P l-P k) := by
  have edge {u v : ι} (huv : R u v) : 0 ≤ dot (P j-P i) (P v-P u) := by
    induction h₁ with
    | refl => simp [dot]
    | @tail a b _ hab ih =>
      rw [show P b-P i=(P a-P i)+(P b-P a) by abel,dot_sum_left]
      exact add_nonneg ih (hpos hab huv)
  induction h₂ with
  | refl => simp [dot]
  | @tail a b _ hab ih =>
    rw [show P b-P k=(P a-P k)+(P b-P a) by abel,dot_sum_right]
    exact add_nonneg ih (edge hab)

/-- Connected directed unit steps with pairwise angle at most 60 degrees force a
single unordered diameter. The threshold includes exact 60 degrees in the absence
of a unit triangle. The outputs are the lowest and highest sites in the orientation. -/
theorem unique_diameter {ι : Type*} [Fintype ι] [Nonempty ι] (P : ι → ℂ)
    (hsep : ∀ i j, i ≠ j → 1 ≤ dist (P i) (P j))
    (htri : ∀ i j k, dist (P i) (P j)=1 → dist (P j) (P k)=1 → dist (P i) (P k) ≠ 1)
    (R : ι → ι → Prop) (hunit : ∀ {i j}, R i j → dist (P i) (P j)=1)
    (hconn : ∀ i j, ReflTransGen (fun x y => R x y ∨ R y x) i j)
    (height : ι → ℝ) (hinc : ∀ {i j}, R i j → height i < height j)
    (hangle : ∀ {i j k l}, R i j → R k l →
      1/2 ≤ (P j-P i).re*(P l-P k).re+(P j-P i).im*(P l-P k).im) :
    ∃ a b : ι, ∀ i j, dist (P a) (P b) ≤ dist (P i) (P j) →
      (i=a ∧ j=b) ∨ (i=b ∧ j=a) := by
  classical
  have hdot {i j k l : ι} (h : R i j) (h' : R k l) : 1/2 ≤ dot (P j-P i) (P l-P k) :=
    hangle h h'
  have fork {x y z : ι} (hxy : dist (P x) (P y)=1) (hxz : dist (P x) (P z)=1)
      (h : 1/2 ≤ dot (P y-P x) (P z-P x)) : y=z := by
    by_contra hne
    have hreverse : dot (P x-P y) (P z-P x) = -dot (P y-P x) (P z-P x) := by
      simp only [dot,Complex.sub_re,Complex.sub_im]; ring
    have hsq := dist_concat (P y) (P x) (P z)
    rw [dist_comm (P y) (P x),hxy,hxz,hreverse] at hsq
    have hbound := hsep y z hne
    have hunit' : dist (P y) (P z)=1 := by nlinarith only [hsq,h,hbound,sq_nonneg (dist (P y) (P z)-1)]
    exact htri x y z hxy hunit' hxz
  have hout : Relator.RightUnique R := fun {_ _ _} h h' => fork (hunit h) (hunit h') (hdot h h')
  have hin {i j k : ι} (h : R i k) (h' : R j k) : i=j := by
    apply fork ((dist_comm _ _).trans (hunit h)) ((dist_comm _ _).trans (hunit h'))
    have he : dot (P i-P k) (P j-P k)=dot (P k-P i) (P k-P j) := by
      simp only [dot,Complex.sub_re,Complex.sub_im]; ring
    rw [he]
    exact hdot h h'
  obtain ⟨a,_,hmin⟩ := Finset.univ.exists_min_image height Finset.univ_nonempty
  obtain ⟨b,_,hmax⟩ := Finset.univ.exists_max_image height Finset.univ_nonempty
  have from_a (i : ι) := from_bottom (R := R) hin height hinc a (fun i => hmin i (by simp)) (hconn a i)
  have cmp (i j : ι) := ReflTransGen.total_of_right_unique hout (from_a i) (from_a j)
  have monotone {i j : ι} (hr : ReflTransGen R i j) : i=j ∨ height i < height j := by
    induction hr with
    | refl => exact Or.inl rfl
    | tail _ hstep ih =>
      exact Or.inr (ih.elim (fun he => he ▸ hinc hstep) (fun hh => hh.trans (hinc hstep)))
  have to_b (i : ι) : ReflTransGen R i b := by
    rcases cmp i b with h | h
    · exact h
    · rcases monotone h with he | ht
      · rw [he]
      · exact ((hmax i (by simp)).not_gt ht).elim
  have inj : Function.Injective P := by
    intro i j h
    by_contra hn
    have h' := hsep i j hn
    rw [h,dist_self] at h'
    norm_num at h'
  have forward (i j : ι) (hr : ReflTransGen R i j)
      (hij : dist (P a) (P b) ≤ dist (P i) (P j)) : i=a ∧ j=b := by
    have hnon {u v x y : ι} (hu : R u v) (hx : R x y) :
        0 ≤ dot (P v-P u) (P y-P x) := by linarith only [hdot hu hx]
    have h₁ := along_paths P hnon (from_a i) hr
    have h₂ := along_paths P hnon (from_a j) (to_b j)
    have e₁ := dist_concat (P a) (P i) (P j)
    have e₂ := dist_concat (P a) (P j) (P b)
    have hs := (sq_le_sq₀ (show 0 ≤ dist (P a) (P b) from dist_nonneg) dist_nonneg).mpr hij
    have hz₁ : dist (P a) (P i)=0 := by nlinarith only [h₁,h₂,e₁,e₂,hs,sq_nonneg (dist (P j) (P b))]
    have hz₂ : dist (P j) (P b)=0 := by nlinarith only [h₁,h₂,e₁,e₂,hs,sq_nonneg (dist (P a) (P i))]
    exact ⟨(inj (dist_eq_zero.mp hz₁)).symm,inj (dist_eq_zero.mp hz₂)⟩
  refine ⟨a,b,?_⟩
  intro i j h
  rcases cmp i j with h₁ | h₂
  · exact Or.inl (forward i j h₁ h)
  · obtain ⟨hj,hi⟩ := forward j i h₂ (h.trans_eq (dist_comm _ _))
    exact Or.inr ⟨hi,hj⟩

#print axioms unique_diameter

end W57.NarrowDirections
