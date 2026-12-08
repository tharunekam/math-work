import OriginalMajorityBiaffinePropagation

namespace E138Regularity.Higher.Majority
open Finset

/-- Finite double counting for the two-point propagation. The last strict
input is the exact integral budget L+(L+1)|A|<2d|A|. -/
theorem majority_incidence_witnesses {X Y : Type*} [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] (N : X→Finset Y) (A : Finset Y) (d : ℕ)
    (degree : ∀ y, (∃ x, y∈N x) → d≤(univ.filter (fun x : X => y∈N x)).card)
    (active : ∀ y∈A, ∃ x, y∈N x)
    (budget : Fintype.card X+(Fintype.card X+1)*A.card<2*d*A.card) :
    ∃ G : Finset X,
      (∀ x∈G, 1<(A∩N x).card) ∧
      ∀ y, (∃ x, y∈N x) → 1<(G∩univ.filter (fun x : X => y∈N x)).card := by
  classical
  let G := univ.filter (fun x : X => 1<(A∩N x).card)
  have bar (x : X) : (A∩N x).card≤1+(if x∈G then 1 else 0)*A.card := by
    by_cases hx : x∈G
    · rw [if_pos hx,one_mul]
      have bound : (A∩N x).card≤A.card := Finset.card_le_card Finset.inter_subset_left
      omega
    · rw [if_neg hx,zero_mul,add_zero]
      exact le_of_not_gt (fun h => hx (mem_filter.mpr ⟨mem_univ _,h⟩))
  have filter_eq (x : X) : A.filter (fun y => y∈N x)=A∩N x := by
    ext y
    simp
  have total : d*A.card≤∑ x : X, (A∩N x).card := calc
    d*A.card = ∑ _y∈A, d := by simp [Nat.mul_comm]
    _ ≤ ∑ y∈A, (univ.filter (fun x : X => y∈N x)).card :=
      sum_le_sum (fun y hy => degree y (active y hy))
    _ = ∑ y∈A, ∑ x : X, if y∈N x then (1:ℕ) else 0 := by simp
    _ = ∑ x : X, ∑ y∈A, if y∈N x then (1:ℕ) else 0 := sum_comm
    _ = ∑ x : X, (A∩N x).card := by simp only [sum_boole,Nat.cast_id,filter_eq]
  have ceiling := Finset.sum_le_sum (s:=univ) (fun x _ => bar x)
  rw [sum_add_distrib,←sum_mul] at ceiling
  have indicator : (∑ x : X, if x∈G then (1:ℕ) else 0)=G.card := by simp
  rw [indicator] at ceiling
  simp only [sum_const,card_univ,nsmul_eq_mul,mul_one] at ceiling
  have mass : d*A.card≤Fintype.card X+G.card*A.card := total.trans ceiling
  have many : Fintype.card X+1<G.card+d := by
    by_contra! small
    have h := Nat.mul_le_mul_right A.card small
    rw [Nat.add_mul] at h
    have twice : 2*d*A.card=d*A.card+d*A.card := by ring
    rw [twice] at budget
    omega
  refine ⟨G,fun _ hx => (mem_filter.mp hx).2,?_⟩
  intro y hy
  let B := univ.filter (fun x : X => y∈N x)
  have sz : d≤B.card := degree y hy
  have bound := Finset.card_le_univ (G∪B)
  have balance := Finset.card_union_add_card_inter G B
  change 1<(G∩B).card
  omega

/-- The exact scalar physical bilinear-affine polynomial under an actual
finite column degree and the two chosen genuine rows. No abstract incidence
or agreement premises remain beyond the original local affine formulas. -/
theorem physical_majority_biaffine_plane {X Y K : Type*} [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] [Field K] (cx : X→K) (cy : Y→K)
    (ix : Function.Injective cx) (iy : Function.Injective cy)
    (N : X→Finset Y) (row : X→K×K) (col : Y→K×K)
    (consistent : ∀ x y, y∈N x → line (row x) (cy y)=line (col y) (cx x))
    (x₀ x₁ : X) (distinct : x₀≠x₁) (d : ℕ)
    (degree : ∀ y, (∃ x, y∈N x) → d≤(univ.filter (fun x : X => y∈N x)).card)
    (budget : Fintype.card X+(Fintype.card X+1)*(N x₀∩N x₁).card <
      2*d*(N x₀∩N x₁).card) :
    ∃ a b c e : K, ∀ x y, y∈N x →
      line (row x) (cy y)=a+b*cx x+c*cy y+e*cx x*cy y := by
  classical
  let A := N x₀∩N x₁
  obtain ⟨G,grow,close⟩ := majority_incidence_witnesses N A d degree
    (fun y hy => ⟨x₀,(mem_inter.mp hy).1⟩) budget
  apply physical_biaffine_of_two_point_propagation cx cy (fun x y => y∈N x)
    row col consistent x₀ x₁ (fun eq => distinct (ix eq)) (fun y => y∈A) (fun x => x∈G)
    (fun _ hy => mem_inter.mp hy)
  · intro x hx
    obtain ⟨u,v,hu,hv,ne⟩ := Finset.one_lt_card_iff.mp (grow x hx)
    obtain ⟨au,nu⟩ := mem_inter.mp hu
    obtain ⟨av,nv⟩ := mem_inter.mp hv
    exact ⟨u,v,fun h => ne (iy h),au,av,nu,nv⟩
  · intro y hy
    obtain ⟨u,v,hu,hv,ne⟩ := Finset.one_lt_card_iff.mp (close y hy)
    obtain ⟨gu,nu⟩ := mem_inter.mp hu
    obtain ⟨gv,nv⟩ := mem_inter.mp hv
    exact ⟨u,v,fun h => ne (ix h),gu,gv,(mem_filter.mp nu).2,(mem_filter.mp nv).2⟩

end E138Regularity.Higher.Majority
