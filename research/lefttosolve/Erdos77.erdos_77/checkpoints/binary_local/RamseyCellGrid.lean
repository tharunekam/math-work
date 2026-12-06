import RamseyCellBooks
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith

namespace Erdos77CellRules

open Finset Erdos77Rules

theorem many_heavy (N q L : ℕ) (pos : 0<N) (qp : 0<q) (small : 2*q*L≤N)
    (D : Fin N→ℕ) (cap : ∀v,D v≤N) (mass : N*N≤q*∑v,D v) :
    L≤(univ.filter (fun v=>L≤D v)).card :=by
  classical
  let X:=univ.filter (fun v=>L≤D v)
  let Y:=univ.filter (fun v=>¬ L≤D v)
  have split : (∑v∈X,D v)+(∑v∈Y,D v)=∑v,D v:=
    sum_filter_add_sum_filter_not univ (fun v=>L≤D v) D
  have ex : (∑v∈X,D v)≤X.card*N :=by
    simpa only [sum_const,nsmul_eq_mul,Nat.cast_id] using sum_le_sum (s:=X) (fun v _=>cap v)
  have ey : (∑v∈Y,D v)≤Y.card*L :=by
    have h (v) (hv : v∈Y) : D v≤L:=(Nat.lt_of_not_ge (mem_filter.mp hv).2).le
    simpa only [sum_const,nsmul_eq_mul,Nat.cast_id] using sum_le_sum h
  have cy : Y.card≤N:=by simpa only [Fintype.card_fin] using (Finset.card_le_univ Y)
  change L≤X.card
  by_contra! h
  have less:=Nat.mul_lt_mul_of_pos_right h pos
  have a:=Nat.mul_le_mul_right L cy
  have tot : (∑v,D v)<2*L*N:=by nlinarith only [split,ex,ey,a,less]
  have scaled:=Nat.mul_lt_mul_of_pos_left tot qp
  have upper:=Nat.mul_le_mul_right N small
  nlinarith only [scaled,upper,mass]

/-- Any labels on the cells and any two-label/seed-color truth table
force a t-by-s monochromatic embedding under these finite integer tests. -/
theorem arbitrary_cell_grid (N q k t s A B L : ℕ) (pos : 0<N) (qp : 0<q)
    (small : 2*q*L≤N) (ht : t≤A) (hA : A≤L)
    (rowR : SimpleGraph.classicalRamsey t k≤A) (colR : SimpleGraph.classicalRamsey s k≤B)
    (disjoint : B+(t-1)*s≤L)
    (mass : (B-1)*(N.choose t)*(A.choose t)<L*L.choose t)
    (G H : SimpleGraph (Fin N)) (gr : G.CliqueFree k) (gb : Gᶜ.CliqueFree k)
    (hr : H.CliqueFree k) (hb : Hᶜ.CliqueFree k)
    (lab : Fin N×Fin N→Fin q) (f : Fin q→Fin q→Bool→Bool→Bool) :
    ∃c,∃e : Fin t×Fin s↪Fin N×Fin N,mono (cellRule (colorOf G) (colorOf H) lab f) c e :=by
  classical
  let col (a : Fin q) (w : Fin N):=univ.filter (fun v=>lab (v,w)=a)
  let row (a : Fin q) (v : Fin N):=univ.filter (fun w=>lab (v,w)=a)
  let freq (a : Fin q):=∑w,(col a w).card
  have partition (w : Fin N) : N=∑a,(col a w).card :=by
    simpa only [col,card_univ,Fintype.card_fin] using
      card_eq_sum_card_fiberwise (s:=(univ:Finset (Fin N))) (t:=(univ:Finset (Fin q)))
        (f:=fun v=>lab (v,w)) (fun _ _=>mem_univ _)
  have total : N*N=∑a,freq a :=by
    calc
      N*N = ∑_w : Fin N,N :=by simp
      _ = ∑w : Fin N,∑a,(col a w).card :=sum_congr rfl (fun w _=>partition w)
      _ = ∑a,freq a :=sum_comm
  have populated : (univ:Finset (Fin q)).Nonempty:=⟨⟨0,qp⟩,mem_univ _⟩
  obtain ⟨a,_,maximal⟩:=exists_max_image univ freq populated
  have frequent : N*N≤q*(freq a) :=by
    rw [total]
    simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id] using
      sum_le_sum (s:=univ) (fun b hb=>maximal b hb)
  let X:=univ.filter (fun v=>L≤(row a v).card)
  let Y:=univ.filter (fun w=>L≤(col a w).card)
  have count : (∑v,(row a v).card)=freq a:=
    Erdos77Moments.sum_card_filter_swap univ univ (fun v w=>lab (v,w)=a)
  have manyX : L≤X.card:=many_heavy N q L pos qp small _ (fun v=>by
    simpa only [Fintype.card_fin] using (Finset.card_le_univ (row a v))) (by rwa [count])
  have manyY : L≤Y.card:=many_heavy N q L pos qp small _ (fun w=>by
    simpa only [Fintype.card_fin] using (Finset.card_le_univ (col a w))) frequent
  have roomX (v) (hv : v∈X) : B+(t-1)*s≤(row a v).card:=disjoint.trans (mem_filter.mp hv).2
  have roomY (w) (hw : w∈Y) : B+(t-1)*s≤(col a w).card:=disjoint.trans (mem_filter.mp hw).2
  rcases classify (f a a) with ⟨c,fixed⟩|⟨c,d,constant⟩|⟨c,d,constant⟩
  · refine ⟨c,diagonal_rectangle G H lab f a c fixed univ Y (col a) ht hA rowR colR gr gb hr hb
      (fun _ _=>subset_univ _) (fun _ _ _ hv=>(mem_filter.mp hv).2)
      (fun _ hw=>(mem_filter.mp hw).2) ?_⟩
    simpa only [card_univ,Fintype.card_fin] using
      mass.trans_le (Nat.mul_le_mul_right (L.choose t) manyY)
  · exact ⟨d,row_book G H lab f a c d constant X (row a) (rowR.trans (hA.trans manyX))
      (fun v hv=>(Nat.add_le_add_right colR _).trans (roomX v hv)) gr gb hr hb
      (fun _ _ _ hw=>(mem_filter.mp hw).2)⟩
  · exact ⟨d,column_book G H lab f a c d constant Y (col a) (rowR.trans (hA.trans manyY))
      (fun w hw=>(Nat.add_le_add_right colR _).trans (roomY w hw)) gr gb hr hb
      (fun _ _ _ hv=>(mem_filter.mp hv).2)⟩

end Erdos77CellRules

#print axioms Erdos77CellRules.many_heavy
#print axioms Erdos77CellRules.arbitrary_cell_grid
