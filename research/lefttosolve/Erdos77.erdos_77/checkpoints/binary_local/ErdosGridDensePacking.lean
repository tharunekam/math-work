import ErdosGridRulesNative

namespace Erdos77Grid

open Finset Erdos77Pivot

theorem left_index_mono {a b k : ℕ} (le : a≤b) :
    SimpleGraph.classicalRamsey a k≤SimpleGraph.classicalRamsey b k :=by
  apply Nat.le_of_not_gt
  intro gt
  obtain ⟨G,red,blue⟩:=Erdos77Bounds.exists_ramseyFree_of_lt gt
  rcases Erdos77Bounds.classicalRamsey_attained b k G with inG|inB
  · exact inG.not_cliqueFree (red.mono le)
  · exact inB.not_cliqueFree blue

/-- A critical graph can lose almost a 1−1/d fraction of all vertices
while retaining a red r-clique, for d(r−1)+1≤k. Hence disjoint r-cliques
in each color separately cover that fraction up to rounding by r. -/
theorem dense_packing {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (k r d m : ℕ) (two : 2≤r) (factor : 2≤d)
    (fits : d*(r-1)+1≤k) (order : SimpleGraph.diagonalRamsey k-1≤Fintype.card V)
    (blue : Gᶜ.CliqueFree k) (area : d*m*r≤(d-1)*Fintype.card V) :
    ∃F : Fin m→Finset V,(∀i,G.IsNClique r (F i)) ∧ Pairwise (fun i j=>Disjoint (F i) (F j)) :=by
  classical
  let n:=Fintype.card V
  have kbig : 3≤k :=by
    have prod:=Nat.mul_le_mul (show 2≤d from factor) (show 1≤r-1 by omega)
    omega
  have dil:=classicalRamsey_positive_dilation (r-1) (k-1) d (by omega) (by omega) (by omega)
  rw [show r-1+1=r by omega,show k-1+1=k by omega] at dil
  have reserve : d*SimpleGraph.classicalRamsey r k≤n+1 :=by
    have bound:=dil.trans (left_index_mono (k:=k) fits)
    change d*SimpleGraph.classicalRamsey r k≤SimpleGraph.diagonalRamsey k at bound
    change SimpleGraph.diagonalRamsey k-1≤n at order
    omega
  obtain ⟨F,good,apart⟩:=pack_cliques G r k m blue univ (by
    intro i before
    rw [card_univ]
    change _≤n
    have quota : d*(i*r)≤(d-1)*n :=by
      calc
        d*(i*r) ≤ d*(m*r) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.le_of_lt before))
        _ = d*m*r := (Nat.mul_assoc _ _ _).symm
        _ ≤ _ := area
    by_contra bad
    have bound:=Nat.mul_le_mul_left d (show n+1≤SimpleGraph.classicalRamsey r k+i*r by omega)
    have split : (d-1)*n+n=d*n :=by rw [←Nat.succ_mul,show d-1+1=d by omega]
    nlinarith only [bound,quota,reserve,split,factor])
  exact ⟨F,fun i=>(good i).2,apart⟩

theorem half_blocks_exist (k n : ℕ) (big : 4≤k) (critical : SimpleGraph.diagonalRamsey k-1≤n) :
    let r:=k/2
    r≤n/(2*r) :=by
  let r:=k/2
  change r≤n/(2*r)
  have r2:2≤r :=by dsimp only [r];omega
  have reserve:=diagonal_order_reserve k r r2 (by dsimp only [r];omega)
  have positive : 1≤SimpleGraph.classicalRamsey r k :=
    (show 1≤k by omega).trans ((second_coordinate_lower k).trans (left_index_mono r2))
  have h : (k-r)*k≤n :=by omega
  apply (Nat.le_div_iff_mul_le (by omega : 0<2*r)).2
  calc
    r*(2*r) ≤ (k-r)*k := Nat.mul_le_mul (by dsimp only [r];omega) (by dsimp only [r];omega)
    _ ≤ _ := h

end Erdos77Grid

namespace Erdos77Rules

open Erdos77Grid Finset

/-- Two half-index packs exist at the same cardinal scale in an actual
critical graph, one for either requested color. -/
theorem dense_half_embeddings {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (k m : ℕ) (big : 4≤k) (order : SimpleGraph.diagonalRamsey k-1≤Fintype.card V)
    (red : G.CliqueFree k) (blue : Gᶜ.CliqueFree k) (area : 2*m*(k/2)≤Fintype.card V)
    (c : Bool) :
    ∃ q : Fin m×Fin (k/2)↪V,∀i,mono (colorOf G) c (fun j=>q (i,j)) :=by
  have other : (shade G c)ᶜ.CliqueFree k:=by cases c <;> simp [shade,red,blue]
  obtain ⟨F,hit,pair⟩:=dense_packing (shade G c) k (k/2) 2 m (by omega) (by decide)
    (by omega) order other (by simpa using area)
  exact pack_as_embedding G c F hit pair

end Erdos77Rules

#print axioms Erdos77Grid.left_index_mono
#print axioms Erdos77Grid.dense_packing
#print axioms Erdos77Grid.half_blocks_exist
#print axioms Erdos77Rules.dense_half_embeddings
