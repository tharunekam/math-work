import RamseyMixedGraph
import RamseyMajorityArithmetic

namespace Erdos77Overlap

open Finset SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

theorem mixed_count_compl (u v : V) : mixedCount Gᶜ u v = mixedCount G v u := by
  classical
  rw [mixedCount,mixedCount,SimpleGraph.compl_compl,Finset.inter_comm]

private theorem colors_add (v : V) : G.degree v+Gᶜ.degree v=Fintype.card V-1 := by
  have bound := G.degree_lt_card_verts v
  rw [SimpleGraph.degree_compl]
  omega

theorem no_tied_degree (D : ℕ) (cap : ∀ u v,mixedCount G u v≤D)
    (large : 4*D < Fintype.card V-1) (v : V) : G.degree v ≠ Gᶜ.degree v := by
  intro tie
  have product := degree_product_of_mixed_cap G D cap v
  have charged := Nat.mul_le_mul_left 2 product
  have small := majority_deficit (Fintype.card V-1) (G.degree v) (Gᶜ.degree v) D 0
    (by omega) (colors_add G v) (by omega) (by omega) (by simpa only [Nat.zero_mul,Nat.add_zero] using charged)
  omega

/-- Once the mixed cap is less than a quarter of the number of other
vertices, a weakly larger class of red-biased vertices forces every
vertex to favor red. -/
theorem red_of_large_class (D : ℕ) (cap : ∀ u v,mixedCount G u v≤D)
    (large : 4*D < Fintype.card V-1)
    (hclass : Fintype.card V-1 ≤ 2*(Finset.univ.filter (fun i : V => Gᶜ.degree i≤G.degree i)).card)
    (v : V) : Gᶜ.degree v < G.degree v := by
  classical
  let R := G.neighborFinset v
  let B := Gᶜ.neighborFinset v
  let r := G.degree v
  let b := Gᶜ.degree v
  let m := Fintype.card V-1
  let P := fun i : V => Gᶜ.degree i≤G.degree i
  let H := Finset.univ.filter P
  let X := (B.filter P).card
  have add : r+b=m := colors_add G v
  have head : 4*D<m := large
  have cut : r*b=(∑ x∈R,mixedCount G x v)+(∑ y∈B,mixedCount G v y) := anchored_mixed_sum G v
  by_contra! low
  have tie := no_tied_degree G D cap large v
  have low' : r<b := by change G.degree v<Gᶜ.degree v; omega
  have inc : H ⊆ R ∪ B.filter P := by
    intro i hi
    have hp : P i := (Finset.mem_filter.mp hi).2
    by_cases edge : G.Adj v i
    · exact Finset.mem_union_left _ (SimpleGraph.mem_neighborFinset.mpr edge)
    · have ne : v≠i := by rintro rfl; exact (Nat.not_le_of_lt low') hp
      exact Finset.mem_union_right _ (Finset.mem_filter.mpr
        ⟨SimpleGraph.mem_neighborFinset.mpr ((SimpleGraph.compl_adj G v i).mpr ⟨ne,edge⟩),hp⟩)
  have hcard : H.card≤r+X := (Finset.card_le_card inc).trans (Finset.card_union_le _ _)
  have twice : m≤2*H.card := hclass
  have many : b-r≤2*X := by omega
  have eachBlue (y : V) : 2*mixedCount G v y+(if P y then b-r else 0)≤2*D := by
    by_cases py : P y
    · have swap := mixed_reversal G v y
      have bound := cap y v
      have sumy := colors_add G y
      change Gᶜ.degree y≤G.degree y at py
      change r+b=Fintype.card V-1 at add
      change mixedCount G v y+G.degree y=mixedCount G y v+r at swap
      rw [if_pos py]
      omega
    · rw [if_neg py,Nat.add_zero]
      exact Nat.mul_le_mul_left 2 (cap v y)
  have eachRed := Finset.sum_le_sum (s:=R) (fun x _ => Nat.mul_le_mul_left 2 (cap x v))
  have chargedBlue := Finset.sum_le_sum (s:=B) (fun y _ => eachBlue y)
  have fees : (∑ y∈B,if P y then b-r else 0)=X*(b-r) := by
    rw [←Finset.sum_filter]
    simp only [Finset.sum_const,nsmul_eq_mul,Nat.cast_id,X]
  have redSum : (∑ x∈R,2*mixedCount G x v) = 2*(∑ x∈R,mixedCount G x v) :=
    (Finset.mul_sum _ _ _).symm
  have blueSum : (∑ y∈B,2*mixedCount G v y+(if P y then b-r else 0)) =
      2*(∑ y∈B,mixedCount G v y)+X*(b-r) := by
    rw [Finset.sum_add_distrib,←Finset.mul_sum,fees]
  have redBound : (∑ _x∈R,2*D)=r*(2*D) := by
    change (∑ _x∈R,2*D)=R.card*(2*D)
    simp only [Finset.sum_const,nsmul_eq_mul,Nat.cast_id]
  have blueBound : (∑ _y∈B,2*D)=b*(2*D) := by
    change (∑ _y∈B,2*D)=B.card*(2*D)
    simp only [Finset.sum_const,nsmul_eq_mul,Nat.cast_id]
  rw [redSum,redBound] at eachRed
  rw [blueSum,blueBound] at chargedBlue
  have both := Nat.add_le_add eachRed chargedBlue
  have charged : 2*(r*b)+X*(b-r)≤2*(m*D) := by
    rw [cut,Nat.mul_add]
    rw [←Nat.add_mul,add] at both
    have rearrange : m*(2*D)=2*(m*D) := by ac_rfl
    rw [rearrange] at both
    omega
  have small := majority_deficit m r b D X (by omega) add (by omega) many charged
  omega

/-- Above the quarter threshold a single majority color works
simultaneously at every vertex. -/
theorem uniform_majority (D : ℕ) (cap : ∀ u v,mixedCount G u v≤D)
    (large : 4*D < Fintype.card V-1) :
    (∀ v,Gᶜ.degree v<G.degree v) ∨ (∀ v,G.degree v<Gᶜ.degree v) := by
  classical
  let P := fun v : V => Gᶜ.degree v≤G.degree v
  let H := Finset.univ.filter P
  let U := Finset.univ.filter (fun v : V => ¬ P v)
  have split : H.card+U.card=Fintype.card V := by
    simpa only [H,U,Finset.card_univ] using Finset.card_filter_add_card_filter_not Finset.univ P
  by_cases red : Fintype.card V-1≤2*H.card
  · exact Or.inl (red_of_large_class G D cap large red)
  · right
    have incl : U ⊆ Finset.univ.filter (fun v : V => Gᶜᶜ.degree v≤Gᶜ.degree v) := by
      intro v hv
      have notP := (Finset.mem_filter.mp hv).2
      change ¬Gᶜ.degree v≤G.degree v at notP
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by rw [SimpleGraph.compl_compl]; omega⟩
    have amount := Finset.card_le_card incl
    have answer := red_of_large_class Gᶜ D
      (fun u v => by simpa only [mixed_count_compl] using cap v u) large (by omega)
    simpa only [SimpleGraph.compl_compl] using answer

end Erdos77Overlap

#print axioms Erdos77Overlap.mixed_count_compl
#print axioms Erdos77Overlap.no_tied_degree
#print axioms Erdos77Overlap.red_of_large_class
#print axioms Erdos77Overlap.uniform_majority
