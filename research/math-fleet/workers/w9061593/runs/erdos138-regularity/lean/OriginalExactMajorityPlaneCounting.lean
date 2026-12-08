import OriginalMajorityBiaffineIncidence
import OriginalExactMajorityBipartiteBudget

namespace E138Regularity.Higher.Majority
open Finset

/-- Count the same genuine incidences first by rows and then by columns,
also when the row and column sets have already been restricted. -/
theorem original_plane_incidence_sum {X Y : Type*} [DecidableEq X] [DecidableEq Y]
    (N : X→Finset Y) (U : Finset X) (A : Finset Y) :
    (∑ x∈U, (A∩N x).card)=∑ y∈A, (U.filter (fun x => y∈N x)).card := by
  classical
  have eq (x : X) : A.filter (fun y => y∈N x)=A∩N x := by ext y; simp
  calc
    _ = ∑ x∈U, ∑ y∈A, if y∈N x then (1:ℕ) else 0 := by
      simp only [sum_boole,Nat.cast_id,eq]
    _ = ∑ y∈A, ∑ x∈U, if y∈N x then (1:ℕ) else 0 := sum_comm
    _ = _ := by simp

/-- One other physical row agrees with the fixed row on the full required
average number of genuine common columns. -/
theorem dense_original_pair_anchor {X Y : Type*} [Fintype X] [DecidableEq X] [DecidableEq Y]
    (N : X→Finset Y) (x₀ : X) (dX dY : ℕ) (room : 1<Fintype.card X)
    (seed : dY≤(N x₀).card)
    (degree : ∀ y∈N x₀, dX≤(univ.filter (fun x : X => y∈N x)).card) :
    ∃ x₁ : X, x₀≠x₁ ∧ dY*(dX-1)≤(N x₀∩N x₁).card*(Fintype.card X-1) := by
  classical
  let U := (univ : Finset X).erase x₀
  have size : U.card=Fintype.card X-1 := by simp [U]
  have nonempty : U.Nonempty := card_pos.mp (by omega)
  have lower (y : Y) (hy : y∈N x₀) : dX-1≤(U.filter (fun x => y∈N x)).card := by
    let D := univ.filter (fun x : X => y∈N x)
    have old : dX≤D.card := degree y hy
    have same : U.filter (fun x => y∈N x)=D.erase x₀ := by
      ext x
      simp [U,D,and_assoc,and_left_comm,and_comm]
    have member : x₀∈D := mem_filter.mpr ⟨mem_univ _,hy⟩
    rw [same,card_erase_of_mem member]
    omega
  obtain ⟨x₁,hx,best⟩ := exists_max_image U (fun x => (N x₀∩N x).card) nonempty
  refine ⟨x₁,fun bad => (mem_erase.mp hx).1 bad.symm,?_⟩
  calc
    dY*(dX-1) ≤ (N x₀).card*(dX-1) := Nat.mul_le_mul_right _ seed
    _ = ∑ _y∈N x₀, (dX-1) := by simp
    _ ≤ ∑ y∈N x₀, (U.filter (fun x => y∈N x)).card := sum_le_sum lower
    _ = ∑ x∈U, (N x₀∩N x).card := (original_plane_incidence_sum N U (N x₀)).symm
    _ ≤ ∑ _x∈U, (N x₀∩N x₁).card := sum_le_sum (fun x h => best x h)
    _ = _ := by simp only [sum_const,nsmul_eq_mul,size,Nat.mul_comm]

/-- The sharp double count. A genuine row outside G has at most one
incident anchor, and a row in G can use at most all of A. -/
theorem restricted_majority_edges {X Y : Type*} [Fintype X] [DecidableEq X] [DecidableEq Y]
    (N : X→Finset Y) (A : Finset Y) (d : ℕ)
    (degree : ∀ y∈A, d≤(univ.filter (fun x : X => y∈N x)).card) :
    let G := univ.filter (fun x : X => 1<(A∩N x).card)
    d*A.card+G.card≤Fintype.card X+G.card*A.card := by
  classical
  let G := univ.filter (fun x : X => 1<(A∩N x).card)
  change d*A.card+G.card≤Fintype.card X+G.card*A.card
  have point (x : X) : (A∩N x).card+(if x∈G then 1 else 0) ≤
      1+(if x∈G then 1 else 0)*A.card := by
    by_cases hx : x∈G
    · rw [if_pos hx,one_mul]
      have cap : (A∩N x).card≤A.card := card_le_card inter_subset_left
      omega
    · rw [if_neg hx,zero_mul,add_zero,add_zero]
      exact le_of_not_gt (fun h => hx (mem_filter.mpr ⟨mem_univ _,h⟩))
  have total := sum_le_sum (s:=univ) (fun x _ => point x)
  rw [sum_add_distrib,sum_add_distrib,←sum_mul] at total
  have ind : (∑ x : X, if x∈G then (1:ℕ) else 0)=G.card := by simp
  rw [ind] at total
  simp only [sum_const,card_univ,nsmul_eq_mul,mul_one] at total
  have mass : d*A.card≤∑ x : X, (A∩N x).card := calc
    d*A.card = ∑ _y∈A, d := by simp [Nat.mul_comm]
    _ ≤ ∑ y∈A, (univ.filter (fun x : X => y∈N x)).card := sum_le_sum degree
    _ = _ := (original_plane_incidence_sum N univ A).symm
  omega

end E138Regularity.Higher.Majority
