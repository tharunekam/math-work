import Mathlib

namespace Erdos132.BisectorMatching

noncomputable def steps (s : Finset ℝ) (d : ℝ) : Finset (ℝ × ℝ) :=
  (s.product s).filter fun p => p.2-p.1=d

noncomputable def spokes (s : Finset ℝ) (a d : ℝ) : Finset ℝ :=
  s.filter fun y => a^2+y^2=d^2

theorem step_ends {s : Finset ℝ} {d : ℝ} {p : ℝ × ℝ} (hp : p ∈ steps s d) :
    p.1 ∈ s ∧ p.2 ∈ s ∧ p.2-p.1=d := by
  rcases Finset.mem_filter.mp hp with ⟨h, e⟩
  exact ⟨(Finset.mem_product.mp h).1,(Finset.mem_product.mp h).2,e⟩

theorem first_injective (s : Finset ℝ) (d : ℝ) :
    Set.InjOn Prod.fst (↑(steps s d) : Set (ℝ × ℝ)) := by
  intro x hx y hy h
  exact Prod.ext h (by linarith only [(step_ends hx).2.2,(step_ends hy).2.2,h])

theorem last_injective (s : Finset ℝ) (d : ℝ) :
    Set.InjOn Prod.snd (↑(steps s d) : Set (ℝ × ℝ)) := by
  intro x hx y hy h
  exact Prod.ext (by linarith only [(step_ends hx).2.2,(step_ends hy).2.2,h]) h

theorem step_bound (s : Finset ℝ) (d : ℝ) : (steps s d).card ≤ s.card := by
  exact Finset.card_le_card_of_injOn Prod.fst (fun _ h => (step_ends h).1) (first_injective s d)

theorem matching_bound {s : Finset ℝ} {a d : ℝ} (large : a<d)
    (width : ∀ x ∈ s, ∀ y ∈ s, |x-y|≤2*a) :
    2*(steps s d).card ≤ s.card := by
  classical
  let E := steps s d
  let A := E.image Prod.fst
  let B := E.image Prod.snd
  have hA : A.card=E.card := Finset.card_image_of_injOn (first_injective s d)
  have hB : B.card=E.card := Finset.card_image_of_injOn (last_injective s d)
  have dis : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro z hz hz'
    rcases Finset.mem_image.mp hz with ⟨x,hx,h⟩
    rcases Finset.mem_image.mp hz' with ⟨y,hy,h'⟩
    have H := width x.2 (step_ends hx).2.1 y.1 (step_ends hy).1
    have e := le_abs_self (x.2-y.1)
    linarith only [large,(step_ends hx).2.2,(step_ends hy).2.2,h,h',H,e]
  have sub : A∪B ⊆ s := by
    intro z hz
    rcases Finset.mem_union.mp hz with hz | hz
    · rcases Finset.mem_image.mp hz with ⟨x,hx,rfl⟩
      exact (step_ends hx).1
    · rcases Finset.mem_image.mp hz with ⟨x,hx,rfl⟩
      exact (step_ends hx).2.1
  have h := Finset.card_le_card sub
  rw [Finset.card_union_of_disjoint dis,hA,hB] at h
  change 2*E.card≤s.card
  omega

theorem spoke_bound (s : Finset ℝ) (a d : ℝ) : (spokes s a d).card≤2 := by
  classical
  by_cases h : (spokes s a d).Nonempty
  · obtain ⟨z,hz⟩ := h
    have sub : spokes s a d ⊆ {z,-z} := by
      intro y hy
      have h1 := (Finset.mem_filter.mp hy).2
      have h2 := (Finset.mem_filter.mp hz).2
      have c : (y-z)*(y+z)=0 := by nlinarith [h1,h2]
      rcases mul_eq_zero.mp c with e | e
      · simp [sub_eq_zero.mp e]
      · have hneg : y= -z := by linarith
        simp [hneg]
    have bound : ({z,-z} : Finset ℝ).card≤2 :=
      (Finset.card_insert_le z ({-z} : Finset ℝ)).trans (by simp)
    exact (Finset.card_le_card sub).trans bound
  · simp [Finset.not_nonempty_iff_eq_empty.mp h]

theorem short_spoke_bound (s : Finset ℝ) {a d : ℝ} (hd : 0<d) (small : d≤a) :
    (spokes s a d).card≤1 := by
  classical
  have sub : spokes s a d ⊆ {0} := by
    intro y hy
    have h := (Finset.mem_filter.mp hy).2
    have c := mul_nonneg (sub_nonneg.mpr small) (show 0≤a+d by linarith)
    have e : y=0 := by nlinarith [sq_nonneg y,h,c]
    simp [e]
  simpa using Finset.card_le_card sub

/-- The strict surplus of one physical length in a doubled-diameter
parent forces exactly the two extra sites of the equilateral diamond. -/
theorem rich_double {s : Finset ℝ} {a d : ℝ} (hd : 0<d)
    (width : ∀ x ∈ s, ∀ y ∈ s, |x-y|≤2*a)
    (rich : s.card+2 < (steps s d).card+2*(spokes s a d).card) :
    s.card=2 ∧ (spokes s a d).card=2 ∧ (steps s d).card=1 ∧ 3*d^2=(2*a)^2 := by
  classical
  have large : a<d := by
    by_contra! small
    have A := step_bound s d
    have B := short_spoke_bound s hd small
    omega
  have bound := matching_bound large width
  have sbound := spoke_bound s a d
  have sub : spokes s a d ⊆ s := Finset.filter_subset _ _
  have cardle := Finset.card_le_card sub
  have cs : s.card=2 := by omega
  have cw : (spokes s a d).card=2 := by omega
  have ce : (steps s d).card=1 := by omega
  have full : spokes s a d=s := Finset.eq_of_subset_of_card_le sub (by omega)
  have non : (steps s d).Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨p,hp⟩ := non
  have ends := step_ends hp
  have h1 : a^2+p.1^2=d^2 :=
    (Finset.mem_filter.mp (show p.1 ∈ spokes s a d by rw [full]; exact ends.1)).2
  have h2 : a^2+p.2^2=d^2 :=
    (Finset.mem_filter.mp (show p.2 ∈ spokes s a d by rw [full]; exact ends.2.1)).2
  have prod : (p.2-p.1)*(p.2+p.1)=0 := by nlinarith [h1,h2]
  have nz : p.2-p.1≠0 := by rw [ends.2.2]; exact ne_of_gt hd
  have opp := (mul_eq_zero.mp prod).resolve_left nz
  have dd : d= -2*p.1 := by linarith only [opp,ends.2.2]
  refine ⟨cs,cw,ce,?_⟩
  rw [dd] at h1 ⊢
  nlinarith [h1]

#print axioms step_bound
#print axioms matching_bound
#print axioms spoke_bound
#print axioms short_spoke_bound
#print axioms rich_double

end Erdos132.BisectorMatching
