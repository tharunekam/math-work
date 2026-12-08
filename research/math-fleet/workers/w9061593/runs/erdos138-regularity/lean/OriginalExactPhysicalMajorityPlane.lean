import OriginalExactMajorityPlaneCounting

namespace E138Regularity.Higher.Majority
open Finset

/-- The sharp floor(L/2)+2 plane theorem on actual finite physical axes.
The shorter axis is X, and either original ordering is available by swapping
the coordinates. Every occupied site satisfies the same scalar polynomial. -/
theorem exact_physical_majority_plane {X Y K : Type*} [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] [Field K] (cx : X→K) (cy : Y→K)
    (ix : Function.Injective cx) (iy : Function.Injective cy)
    (N : X→Finset Y) (row : X→K×K) (col : Y→K×K)
    (consistent : ∀ x y, y∈N x → line (row x) (cy y)=line (col y) (cx x))
    (x₀ : X) (room : 1<Fintype.card X) (shorter : Fintype.card X≤Fintype.card Y)
    (seed : Fintype.card Y/2+2≤(N x₀).card)
    (degree : ∀ y, (∃ x, y∈N x) →
      Fintype.card X/2+2≤(univ.filter (fun x : X => y∈N x)).card) :
    ∃ a b c e : K, ∀ x y, y∈N x →
      line (row x) (cy y)=a+b*cx x+c*cy y+e*cx x*cy y := by
  classical
  let L := Fintype.card X
  let dX := Fintype.card X/2+2
  let dY := Fintype.card Y/2+2
  obtain ⟨x₁,ne,anchor⟩ := dense_original_pair_anchor N x₀ dX dY room seed
    (fun y hy => degree y ⟨x₀,hy⟩)
  let A := N x₀∩N x₁
  let G := univ.filter (fun x : X => 1<(A∩N x).card)
  have active {y : Y} (hy : y∈A) : ∃ x, y∈N x := ⟨x₀,(mem_inter.mp hy).1⟩
  have edges : dX*A.card+G.card≤L+G.card*A.card :=
    restricted_majority_edges N A dX (fun y hy => degree y (active hy))
  have largeX : 2≤dX := by dsimp [dX]; omega
  have largeY : 2≤dY := by dsimp [dY]; omega
  have lx : 1<L := room
  change dY*(dX-1)≤A.card*(L-1) at anchor
  have live : 1≤A.card := by
    by_contra! less
    have z : A.card=0 := by omega
    have positive : 0<dY*(dX-1) := Nat.mul_pos (by omega) (by omega)
    rw [z,zero_mul] at anchor
    omega
  have budget := physical_floor_majority_budget (Fintype.card X) (Fintype.card Y) dX dY
    shorter (Nat.le_refl _) (Nat.le_refl _)
  change (L+1+2≤2*dX) ∧ L<2*dY ∧ (L:ℚ)-1<(dY:ℚ)*(2*(dX:ℚ)-L-1) at budget
  have sumNat : L + 3 ≤ 2 * dX := by omega
  have sum1 : (L : ℚ) + 3 ≤ 2 * (dX : ℚ) := by exact_mod_cast sumNat
  have ac : (dY:ℚ)*((dX:ℚ)-1)≤(A.card:ℚ)*((L:ℚ)-1) := by
    have h : (dY:ℚ)*((dX-1:ℕ):ℚ)≤(A.card:ℚ)*((L-1:ℕ):ℚ) := by exact_mod_cast anchor
    simpa only [Nat.cast_sub (by omega : 1≤dX),Nat.cast_sub (by omega : 1≤L),Nat.cast_one] using h
  have enough (y : Y) (hy : ∃ x, y∈N x) :
      1<(G∩univ.filter (fun x : X => y∈N x)).card := by
    let B := univ.filter (fun x : X => y∈N x)
    change 1<(G∩B).card
    by_contra! small
    have sz : dX≤B.card := degree y hy
    have inside : (G∪B).card≤L := Finset.card_le_univ _
    have balance := Finset.card_union_add_card_inter G B
    have low : G.card+dX≤L+1 := by omega
    have ec : (dX:ℚ)*A.card+G.card≤(L:ℚ)+(G.card:ℚ)*A.card := by exact_mod_cast edges
    have lc : (G.card:ℚ)+dX≤(L:ℚ)+1 := by exact_mod_cast low
    exact exact_bipartite_anchor_contradiction L dX dY A.card G.card
      (by exact_mod_cast lx) (by exact_mod_cast (show 1<dX by omega)) (by exact_mod_cast live)
      (by linarith only [sum1]) budget.2.2 ac (by linarith only [ec]) (by linarith only [lc])
  apply physical_biaffine_of_two_point_propagation cx cy (fun x y => y∈N x)
    row col consistent x₀ x₁ (fun h => ne (ix h)) (fun y => y∈A) (fun x => x∈G)
    (fun _ hy => mem_inter.mp hy)
  · intro x hx
    obtain ⟨u,v,hu,hv,diff⟩ := Finset.one_lt_card_iff.mp ((mem_filter.mp hx).2)
    exact ⟨u,v,fun h => diff (iy h),(mem_inter.mp hu).1,(mem_inter.mp hv).1,
      (mem_inter.mp hu).2,(mem_inter.mp hv).2⟩
  · intro y hy
    obtain ⟨u,v,hu,hv,diff⟩ := Finset.one_lt_card_iff.mp (enough y hy)
    exact ⟨u,v,fun h => diff (ix h),(mem_inter.mp hu).1,(mem_inter.mp hv).1,
      (mem_filter.mp (mem_inter.mp hu).2).2,(mem_filter.mp (mem_inter.mp hv).2).2⟩

end E138Regularity.Higher.Majority
