import RamseyWeightedIncidence
import RamseyCellGrid

/-! Weighted common columns for a monochromatic grid. The non-diagonal tables use the original W16 disjoint-fiber constructions. -/

namespace Erdos77WeightedCells

open Finset Erdos77CellRules Erdos77Rules

theorem weighted_rectangle_in_label {V W A : Type*} [DecidableEq V] [DecidableEq W]
    (G : SimpleGraph V) (H : SimpleGraph W) (lab : V×W→A)
    (f : A→A→Bool→Bool→Bool) (a : A) (c : Bool) (fixed : f a a c c=c)
    (X : Finset V) (Y : Finset W) (nbr : W→Finset V)
    {t s k C B : ℕ} (ht : t≤C) (rowR : SimpleGraph.classicalRamsey t k≤C)
    (colR : SimpleGraph.classicalRamsey s k≤B)
    (gr : G.CliqueFree k) (gb : Gᶜ.CliqueFree k) (hr : H.CliqueFree k) (hb : Hᶜ.CliqueFree k)
    (inside : ∀w∈Y,nbr w⊆X) (same : ∀w∈Y,∀v∈nbr w,lab (v,w)=a)
    (large : ∀w∈Y,C≤(nbr w).card)
    (mass : (B-1)*(X.card.choose t)*(C.choose t)<∑w∈Y,(nbr w).card.choose t) :
    ∃e : Fin t×Fin s↪V×W,mono (cellRule (colorOf G) (colorOf H) lab f) c e ∧ (∀ z, lab (e z) = a) :=by
  classical
  obtain ⟨E,_,eg,many⟩:=clique_with_weighted_columns (shade G c) X Y nbr ht rowR
    (opposite_free G gr gb c) inside large mass
  obtain ⟨D,sub,dh⟩|⟨D,_,bad⟩:=Erdos77Bounds.clique_or_compl_of_classicalRamsey_le_card
    (shade H c) s k (Y.filter (fun w=>E⊆nbr w)) (colR.trans many)
  · let p:=points E eg.card_eq
    let q:=points D dh.card_eq
    let e : Fin t×Fin s↪V×W:=⟨fun z=>(p z.1,q z.2),fun _ _ eq=>
      Prod.ext (p.injective (congrArg Prod.fst eq)) (q.injective (congrArg Prod.snd eq))⟩
    have fill (i : Fin t) (j : Fin s) : lab (p i,q j)=a :=by
      have z:=mem_filter.mp (sub (points_mem D dh.card_eq j))
      exact same (q j) z.1 (p i) (z.2 (points_mem E eg.card_eq i))
    have pg:=points_color G c eg
    have qh:=points_color H c dh
    refine ⟨e,?_,fun z => fill z.1 z.2⟩
    rintro ⟨i,j⟩ ⟨i',j'⟩ ne
    change gridRule (colorOf G) (colorOf H) (f (lab (p i,q j)) (lab (p i',q j'))) (p i,q j) (p i',q j')=c
    rw [fill,fill]
    unfold gridRule
    change (if p i=p i' then colorOf H (q j) (q j') else if q j=q j' then colorOf G (p i) (p i') else f a a (colorOf G (p i) (p i')) (colorOf H (q j) (q j')))=c
    by_cases first:i=i'
    · subst i'
      rw [if_pos rfl]
      exact qh j j' (fun z=>ne (Prod.ext rfl z))
    · rw [if_neg (fun z=>first (p.injective z))]
      by_cases second:j=j'
      · subst j';rw [if_pos rfl];exact pg i i' first
      · rw [if_neg (fun z=>second (q.injective z)),pg i i' first,qh j j' second,fixed]
  · exact ((opposite_free H hr hb c) D bad).elim

theorem diagonal_rectangle_weighted {V W A : Type*} [DecidableEq V] [DecidableEq W]
    (G : SimpleGraph V) (H : SimpleGraph W) (lab : V×W→A)
    (f : A→A→Bool→Bool→Bool) (a : A) (c : Bool) (fixed : f a a c c=c)
    (X : Finset V) (Y : Finset W) (nbr : W→Finset V)
    {t s k C B : ℕ} (ht : t≤C) (rowR : SimpleGraph.classicalRamsey t k≤C)
    (colR : SimpleGraph.classicalRamsey s k≤B)
    (gr : G.CliqueFree k) (gb : Gᶜ.CliqueFree k) (hr : H.CliqueFree k) (hb : Hᶜ.CliqueFree k)
    (inside : ∀w∈Y,nbr w⊆X) (same : ∀w∈Y,∀v∈nbr w,lab (v,w)=a)
    (large : ∀w∈Y,C≤(nbr w).card)
    (mass : (B-1)*(X.card.choose t)*(C.choose t)<∑w∈Y,(nbr w).card.choose t) :
    ∃e : Fin t×Fin s↪V×W,mono (cellRule (colorOf G) (colorOf H) lab f) c e :=by
  obtain ⟨e, hit, _⟩ := weighted_rectangle_in_label G H lab f a c fixed X Y nbr ht rowR colR
    gr gb hr hb inside same large mass
  exact ⟨e, hit⟩

theorem weighted_grid_in_label {Label : Type*} [DecidableEq Label] (N q k t s A B L : ℕ) (pos : 0<N) (qp : 0<q)
    (small : 2*q*L≤N) (ht : t+1≤A) (hA : A≤L)
    (rowR : SimpleGraph.classicalRamsey (t+1) k≤A) (colR : SimpleGraph.classicalRamsey s k≤B)
    (disjoint : B+((t+1)-1)*s≤L)
    (mass : 2*q*((B-1)*(N.choose (t+1))*(A.choose (t+1)))*(t+1)<(N*N)*L.choose t)
    (G H : SimpleGraph (Fin N)) (gr : G.CliqueFree k) (gb : Gᶜ.CliqueFree k)
    (hr : H.CliqueFree k) (hb : Hᶜ.CliqueFree k)
    (lab : Fin N×Fin N→Label) (f : Label→Label→Bool→Bool→Bool) (a : Label)
    (density : N*N ≤ q*(∑ w : Fin N, (univ.filter (fun v : Fin N => lab (v,w)=a)).card)) :
    ∃c,∃e : Fin (t+1)×Fin s↪Fin N×Fin N,mono (cellRule (colorOf G) (colorOf H) lab f) c e ∧ (∀ z, lab (e z) = a) :=by
  classical
  let col (a : Label) (w : Fin N):=univ.filter (fun v=>lab (v,w)=a)
  let row (a : Label) (v : Fin N):=univ.filter (fun w=>lab (v,w)=a)
  let freq (a : Label) := ∑ w, (col a w).card
  have frequent : N*N≤q*(freq a) := density
  let X:=univ.filter (fun v=>L≤(row a v).card)
  let Y:=univ.filter (fun w=>L≤(col a w).card)
  have count : (∑v,(row a v).card)=freq a:=
    Erdos77Moments.sum_card_filter_swap univ univ (fun v w=>lab (v,w)=a)
  have manyX : L≤X.card:=many_heavy N q L pos qp small _ (fun v=>by
    simpa using card_le_card (filter_subset (fun w=>lab (v,w)=a) univ)) (by rwa [count])
  have manyY : L≤Y.card:=many_heavy N q L pos qp small _ (fun w=>by
    simpa using card_le_card (filter_subset (fun v=>lab (v,w)=a) univ)) frequent
  have roomX (v) (hv : v∈X) : B+((t+1)-1)*s≤(row a v).card:=disjoint.trans (mem_filter.mp hv).2
  have roomY (w) (hw : w∈Y) : B+((t+1)-1)*s≤(col a w).card:=disjoint.trans (mem_filter.mp hw).2
  rcases classify (f a a) with ⟨c,fixed⟩|⟨c,d,constant⟩|⟨c,d,constant⟩
  · let heavy := univ.filter (fun w => L+1 ≤ (col a w).card)
    have weight := density_forces_binomial_sum N q L t
      ((B-1)*(N.choose (t+1))*(A.choose (t+1))) (fun w => (col a w).card)
      small frequent mass
    refine ⟨c, weighted_rectangle_in_label G H lab f a c fixed univ heavy (col a)
      ht rowR colR gr gb hr hb (fun _ _ => subset_univ _)
      (fun _ _ _ hv => (mem_filter.mp hv).2) ?_ ?_⟩
    · intro w hw
      exact hA.trans (Nat.le_trans (Nat.le_succ L) (mem_filter.mp hw).2)
    · simpa only [card_univ, Fintype.card_fin] using weight
  · exact ⟨d,row_book_on_atom G H lab f a c d constant X (row a) (rowR.trans (hA.trans manyX))
      (fun v hv=>(Nat.add_le_add_right colR _).trans (roomX v hv)) gr gb hr hb
      (fun _ _ _ hw=>(mem_filter.mp hw).2)⟩
  · exact ⟨d,column_book_on_atom G H lab f a c d constant Y (col a) (rowR.trans (hA.trans manyY))
      (fun w hw=>(Nat.add_le_add_right colR _).trans (roomY w hw)) gr gb hr hb
      (fun _ _ _ hv=>(mem_filter.mp hv).2)⟩

theorem arbitrary_cell_atom_weighted {Label : Type*} [DecidableEq Label] (N q k t s A B L : ℕ) (pos : 0<N) (qp : 0<q)
    (small : 2*q*L≤N) (ht : t+1≤A) (hA : A≤L)
    (rowR : SimpleGraph.classicalRamsey (t+1) k≤A) (colR : SimpleGraph.classicalRamsey s k≤B)
    (disjoint : B+((t+1)-1)*s≤L)
    (mass : 2*q*((B-1)*(N.choose (t+1))*(A.choose (t+1)))*(t+1)<(N*N)*L.choose t)
    (G H : SimpleGraph (Fin N)) (gr : G.CliqueFree k) (gb : Gᶜ.CliqueFree k)
    (hr : H.CliqueFree k) (hb : Hᶜ.CliqueFree k)
    (lab : Fin N×Fin N→Label) (f : Label→Label→Bool→Bool→Bool) (a : Label)
    (density : N*N ≤ q*(∑ w : Fin N, (univ.filter (fun v : Fin N => lab (v,w)=a)).card)) :
    ∃c,∃e : Fin (t+1)×Fin s↪Fin N×Fin N,mono (cellRule (colorOf G) (colorOf H) lab f) c e :=by
  obtain ⟨c,e,hit,_⟩ := weighted_grid_in_label N q k t s A B L pos qp small ht hA rowR colR
    disjoint mass G H gr gb hr hb lab f a density
  exact ⟨c,e,hit⟩

theorem arbitrary_cell_grid_weighted (N q k t s A B L : ℕ) (pos : 0<N) (qp : 0<q)
    (small : 2*q*L≤N) (ht : t+1≤A) (hA : A≤L)
    (rowR : SimpleGraph.classicalRamsey (t+1) k≤A) (colR : SimpleGraph.classicalRamsey s k≤B)
    (disjoint : B+((t+1)-1)*s≤L)
    (mass : 2*q*((B-1)*(N.choose (t+1))*(A.choose (t+1)))*(t+1)<(N*N)*L.choose t)
    (G H : SimpleGraph (Fin N)) (gr : G.CliqueFree k) (gb : Gᶜ.CliqueFree k)
    (hr : H.CliqueFree k) (hb : Hᶜ.CliqueFree k)
    (lab : Fin N×Fin N→Fin q) (f : Fin q→Fin q→Bool→Bool→Bool) :
    ∃c,∃e : Fin (t+1)×Fin s↪Fin N×Fin N,mono (cellRule (colorOf G) (colorOf H) lab f) c e :=by
  classical
  let col (a : Fin q) (w : Fin N):=univ.filter (fun v=>lab (v,w)=a)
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
  exact arbitrary_cell_atom_weighted N q k t s A B L pos qp small ht hA rowR colR disjoint mass
    G H gr gb hr hb lab f a frequent

end Erdos77WeightedCells

#print axioms Erdos77WeightedCells.diagonal_rectangle_weighted
#print axioms Erdos77WeightedCells.arbitrary_cell_grid_weighted
#print axioms Erdos77WeightedCells.arbitrary_cell_atom_weighted
#print axioms Erdos77WeightedCells.weighted_rectangle_in_label
#print axioms Erdos77WeightedCells.weighted_grid_in_label
