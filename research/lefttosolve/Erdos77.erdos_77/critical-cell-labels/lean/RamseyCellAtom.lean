import RamseyCellSufficient

namespace Erdos77CellRules

open Finset Erdos77Rules

/-- A heavy distinguished cell class forces a monochromatic witness entirely
in that class. The ambient coloring is arbitrary on every other edge. -/
theorem atom_grid {A : Type*} [DecidableEq A] (N q k t s C B L : ℕ) (pos : 0<N) (qp : 0<q)
    (small : 2*q*L≤N) (ht : t≤C) (hA : C≤L)
    (rowR : SimpleGraph.classicalRamsey t k≤C) (colR : SimpleGraph.classicalRamsey s k≤B)
    (disjoint : B+(t-1)*s≤L)
    (mass : (B-1)*(N.choose t)*(C.choose t)<L*L.choose t)
    (G H : SimpleGraph (Fin N)) (gr : G.CliqueFree k) (gb : Gᶜ.CliqueFree k)
    (hr : H.CliqueFree k) (hb : Hᶜ.CliqueFree k)
    (lab : Fin N×Fin N→A) (a : A) (table : Bool→Bool→Bool) (K : Color (Fin N×Fin N))
    (agree : ∀x y,lab x=a→lab y=a→x≠y→K x y=gridRule (colorOf G) (colorOf H) table x y)
    (weight : N*N≤q*∑w : Fin N,(univ.filter (fun v : Fin N=>lab (v,w)=a)).card) :
    ∃c,∃e : Fin t×Fin s↪Fin N×Fin N,mono K c e ∧ (∀z,lab (e z)=a) :=by
  classical
  let col (w : Fin N):=univ.filter (fun v=>lab (v,w)=a)
  let row (v : Fin N):=univ.filter (fun w=>lab (v,w)=a)
  let freq:=∑w,(col w).card
  have frequent : N*N≤q*freq:=weight
  let X:=univ.filter (fun v=>L≤(row v).card)
  let Y:=univ.filter (fun w=>L≤(col w).card)
  have count : (∑v,(row v).card)=freq:=
    Erdos77Moments.sum_card_filter_swap univ univ (fun v w=>lab (v,w)=a)
  have manyX : L≤X.card:=many_heavy N q L pos qp small _ (fun v=>by
    simpa using card_le_card (filter_subset (fun w=>lab (v,w)=a) univ)) (by rwa [count])
  have manyY : L≤Y.card:=many_heavy N q L pos qp small _ (fun w=>by
    simpa using card_le_card (filter_subset (fun v=>lab (v,w)=a) univ)) frequent
  have roomX (v) (hv : v∈X) : B+(t-1)*s≤(row v).card:=disjoint.trans (mem_filter.mp hv).2
  have roomY (w) (hw : w∈Y) : B+(t-1)*s≤(col w).card:=disjoint.trans (mem_filter.mp hw).2
  let f : A→A→Bool→Bool→Bool:=fun _ _=>table
  have atom : ∃c,∃e : Fin t×Fin s↪Fin N×Fin N,mono (cellRule (colorOf G) (colorOf H) lab f) c e ∧ (∀z,lab (e z)=a) :=by
    rcases classify (f a a) with ⟨c,fixed⟩|⟨c,d,constant⟩|⟨c,d,constant⟩
    · refine ⟨c,diagonal_rectangle_on_atom G H lab f a c fixed univ Y (col) ht hA rowR colR gr gb hr hb
        (fun _ _=>subset_univ _) (fun _ _ _ hv=>(mem_filter.mp hv).2)
        (fun _ hw=>(mem_filter.mp hw).2) ?_⟩
      simpa only [card_univ,Fintype.card_fin] using
        mass.trans_le (Nat.mul_le_mul_right (L.choose t) manyY)
    · exact ⟨d,row_book_on_atom G H lab f a c d constant X (row) (rowR.trans (hA.trans manyX))
        (fun v hv=>(Nat.add_le_add_right colR _).trans (roomX v hv)) gr gb hr hb
        (fun _ _ _ hw=>(mem_filter.mp hw).2)⟩
    · exact ⟨d,column_book_on_atom G H lab f a c d constant Y (col) (rowR.trans (hA.trans manyY))
        (fun w hw=>(Nat.add_le_add_right colR _).trans (roomY w hw)) gr gb hr hb
        (fun _ _ _ hv=>(mem_filter.mp hv).2)⟩
  obtain ⟨c,e,hit,inside⟩:=atom
  refine ⟨c,e,?_,inside⟩
  intro i j ne
  rw [agree _ _ (inside i) (inside j) (fun z=>ne (e.injective z))]
  exact hit i j ne

end Erdos77CellRules

#print axioms Erdos77CellRules.atom_grid
