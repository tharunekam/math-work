import AffineEqualityRigidity

namespace Erdos132.AffineLockingWitness

open Finset Erdos132.CollinearRare Erdos132.AffineEqualityRigidity
open Erdos132.BinaryGramAxes (gram energy)
open OMA.S_erdos_132 (rareDistances)
open scoped Classical

abbrev Edge := Plane × Plane
abbrev Collision := Edge × Edge

def Valid (A : Finset Plane) (s : Collision) : Prop :=
  s.1 ∈ A.offDiag ∧ s.2 ∈ A.offDiag ∧ dist s.1.1 s.1.2 = dist s.2.1 s.2.2

noncomputable def horizontal (s : Collision) : ℝ :=
  (displacement s.1).1^2-(displacement s.2).1^2

noncomputable def mixed (s : Collision) : ℝ :=
  (displacement s.1).1*(displacement s.1).2-(displacement s.2).1*(displacement s.2).2

noncomputable def determinant (s t : Collision) : ℝ :=
  horizontal s*mixed t-mixed s*horizontal t

private theorem no_annihilator (A : Finset Plane) (few : (rareDistances A).card<A.card/2)
    (u v : ℝ) (nz : u≠0 ∨ v≠0) :
    ¬ ∀ s : Collision, Valid A s → u*horizontal s+v*mixed s=0 := by
  intro law
  apply (not_le_of_gt few) (half_of_gram A u v 0 nz ?_)
  intro e he f hf same
  have h := law (e,f) ⟨he,hf,same⟩
  simp only [horizontal,mixed] at h
  unfold gram
  linear_combination h

/-- Any specified nonzero comparison row has an independent partner in a
below-threshold configuration. -/
theorem second_comparison (A : Finset Plane) (few : (rareDistances A).card<A.card/2)
    (s : Collision) (nz : horizontal s≠0 ∨ mixed s≠0) :
    ∃ t : Collision, Valid A t ∧ determinant s t≠0 := by
  classical
  have coeff : -mixed s≠0 ∨ horizontal s≠0 := nz.elim Or.inr (fun h => Or.inl (neg_ne_zero.mpr h))
  by_contra! none
  apply no_annihilator A few (-mixed s) (horizontal s) coeff
  intro t ht
  have h := none t ht
  unfold determinant at h
  linear_combination h

/-- A below-threshold set contains two equal-length comparisons whose
trace-free quadratic coefficient rows form an invertible two-by-two matrix. -/
theorem two_collisions (A : Finset Plane) (few : (rareDistances A).card<A.card/2) :
    ∃ s t : Collision, Valid A s ∧ Valid A t ∧ determinant s t≠0 := by
  classical
  have first : ∃ s : Collision, Valid A s ∧ (horizontal s≠0 ∨ mixed s≠0) := by
    by_contra! all
    apply no_annihilator A few 1 0 (Or.inl one_ne_zero)
    intro s hs
    simp only [one_mul,zero_mul,add_zero]
    exact (all s hs).1
  obtain ⟨s,hs,nz⟩ := first
  obtain ⟨t,ht,independent⟩ := second_comparison A few s nz
  exact ⟨s,t,hs,ht,independent⟩

private theorem row_equation {A : Finset Plane} {s : Collision} (hs : Valid A s)
    (a b c : ℝ) (preserved : gram a b c (displacement s.1)=gram a b c (displacement s.2)) :
    (a-c)*horizontal s+b*mixed s=0 := by
  have orig := (squared s.1).trans ((congrArg (fun d : ℝ => d^2) hs.2.2).trans (squared s.2).symm)
  unfold gram at preserved
  unfold energy at orig
  unfold horizontal mixed
  linear_combination preserved-c*orig

/-- The two comparisons alone determine the Gram matrix up to scale. -/
theorem gram_from_two {A : Finset Plane} {s t : Collision} (hs : Valid A s) (ht : Valid A t)
    (independent : determinant s t≠0) (a b c : ℝ)
    (p : gram a b c (displacement s.1)=gram a b c (displacement s.2))
    (q : gram a b c (displacement t.1)=gram a b c (displacement t.2)) : a=c ∧ b=0 := by
  have x := row_equation hs a b c p
  have y := row_equation ht a b c q
  have u : (a-c)*determinant s t=0 := by
    unfold determinant
    linear_combination mixed t*x-mixed s*y
  have v : b*determinant s t=0 := by
    unfold determinant
    linear_combination horizontal s*y-horizontal t*x
  exact ⟨sub_eq_zero.mp ((mul_eq_zero.mp u).resolve_right independent),
    (mul_eq_zero.mp v).resolve_right independent⟩

noncomputable def points (s : Collision) : Finset Plane := {s.1.1,s.1.2,s.2.1,s.2.2}

theorem inside {A : Finset Plane} {s : Collision} (hs : Valid A s) : points s ⊆ A := by
  obtain ⟨h₁,h₂,_⟩ := hs
  obtain ⟨a,b,_⟩ := mem_offDiag.mp h₁
  obtain ⟨c,d,_⟩ := mem_offDiag.mp h₂
  intro p hp
  simp only [points,mem_insert,mem_singleton] at hp
  rcases hp with h | h | h | h
  · simpa only [h] using a
  · simpa only [h] using b
  · simpa only [h] using c
  · simpa only [h] using d

theorem on_support {A B : Finset Plane} {s : Collision} (hs : Valid A s)
    (sub : points s ⊆ B) : Valid B s := by
  obtain ⟨first,second,same⟩ := hs
  exact ⟨mem_offDiag.mpr ⟨sub (by simp [points]),sub (by simp [points]),(mem_offDiag.mp first).2.2⟩,
    mem_offDiag.mpr ⟨sub (by simp [points]),sub (by simp [points]),(mem_offDiag.mp second).2.2⟩,same⟩

/-- At most eight actual sites suffice to expose both independent constraints. -/
theorem eight_sites (A : Finset Plane) (few : (rareDistances A).card<A.card/2) :
    ∃ B ⊆ A, B.card≤8 ∧ ∃ s t : Collision, Valid B s ∧ Valid B t ∧ determinant s t≠0 := by
  classical
  obtain ⟨s,t,hs,ht,independent⟩ := two_collisions A few
  refine ⟨points s ∪ points t,union_subset (inside hs) (inside ht),?_,s,t,
    on_support hs subset_union_left,on_support ht subset_union_right,independent⟩
  have h := card_union_le (points s) (points t)
  have a : (points s).card≤4 := card_le_four
  have b : (points t).card≤4 := card_le_four
  omega

end Erdos132.AffineLockingWitness

#print axioms Erdos132.AffineLockingWitness.two_collisions
#print axioms Erdos132.AffineLockingWitness.gram_from_two
#print axioms Erdos132.AffineLockingWitness.eight_sites
