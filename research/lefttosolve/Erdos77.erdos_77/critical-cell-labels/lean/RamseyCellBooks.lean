import RamseyCellGraph

namespace Erdos77CellRules

open Finset Erdos77Rules

private theorem book_data {V W A : Type*} [DecidableEq V] [DecidableEq W]
    (G : SimpleGraph V) (H : SimpleGraph W) (lab : V×W→A) (a : A) (c d : Bool)
    (X : Finset V) (nbr : V→Finset W) {s t k : ℕ}
    (top : SimpleGraph.classicalRamsey t k≤X.card)
    (room : ∀v∈X,SimpleGraph.classicalRamsey s k+(t-1)*s≤(nbr v).card)
    (gr : G.CliqueFree k) (gb : Gᶜ.CliqueFree k) (hr : H.CliqueFree k) (hb : Hᶜ.CliqueFree k)
    (same : ∀v∈X,∀w∈nbr v,lab (v,w)=a) :
    ∃(p : Fin t↪V) (q : Fin t×Fin s↪W),mono (colorOf G) c p ∧
      (∀i,mono (colorOf H) d (fun j=>q (i,j))) ∧ (∀i j,lab (p i,q (i,j))=a) :=by
  classical
  obtain ⟨E,ex,hit⟩|⟨E,_,bad⟩:=Erdos77Bounds.clique_or_compl_of_classicalRamsey_le_card (shade G c) t k X top
  · let p:=points E hit.card_eq
    have px (i : Fin t) : p i∈X:=ex (points_mem E hit.card_eq i)
    obtain ⟨F,inside,apart⟩:=disjoint_from_fibers (shade H d) s k t (opposite_free H hr hb d)
      (fun i=>nbr (p i)) (fun i=>room _ (px i))
    let z (i : Fin t):=points (F i) (inside i).2.card_eq
    have zm (i) (j) : z i j∈F i:=points_mem _ _ j
    let q : Fin t×Fin s↪W:=⟨fun u=>z u.1 u.2,by
      rintro ⟨i,j⟩ ⟨i',j'⟩ eq
      change z i j=z i' j' at eq
      have ii : i=i':=by
        by_contra ne
        have mem:=zm i' j'
        rw [←eq] at mem
        exact (disjoint_left.mp (apart ne)) (zm i j) mem
      subst i'
      exact Prod.ext rfl ((z i).injective eq)⟩
    exact ⟨p,q,points_color G c hit,fun i=>points_color H d (inside i).2,
      fun i j=>same _ (px i) _ ((inside i).1 (zm i j))⟩
  · exact ((opposite_free G gr gb c) E bad).elim

theorem row_book_on_atom {V W A : Type*} [DecidableEq V] [DecidableEq W]
    (G : SimpleGraph V) (H : SimpleGraph W) (lab : V×W→A) (f : A→A→Bool→Bool→Bool)
    (a : A) (c d : Bool) (rule : ∀e,f a a c e=d) (X : Finset V) (nbr : V→Finset W)
    {s t k : ℕ} (top : SimpleGraph.classicalRamsey t k≤X.card)
    (room : ∀v∈X,SimpleGraph.classicalRamsey s k+(t-1)*s≤(nbr v).card)
    (gr : G.CliqueFree k) (gb : Gᶜ.CliqueFree k) (hr : H.CliqueFree k) (hb : Hᶜ.CliqueFree k)
    (same : ∀v∈X,∀w∈nbr v,lab (v,w)=a) :
    ∃e : Fin t×Fin s↪V×W,mono (cellRule (colorOf G) (colorOf H) lab f) d e ∧ (∀z,lab (e z)=a) :=by
  obtain ⟨p,q,pg,qh,fill⟩:=book_data G H lab a c d X nbr top room gr gb hr hb same
  let e : Fin t×Fin s↪V×W:=⟨fun z=>(p z.1,q z),fun _ _ eq=>q.injective (congrArg Prod.snd eq)⟩
  refine ⟨e,?_,fun z=>fill z.1 z.2⟩
  rintro ⟨i,j⟩ ⟨i',j'⟩ ne
  change gridRule (colorOf G) (colorOf H)
    (f (lab (p i,q (i,j))) (lab (p i',q (i',j')))) (p i,q (i,j)) (p i',q (i',j'))=d
  rw [fill,fill]
  unfold gridRule
  change (if p i=p i' then colorOf H (q (i,j)) (q (i',j')) else if q (i,j)=q (i',j') then _ else _)=d
  by_cases eq:i=i'
  · subst i';rw [if_pos rfl];exact qh i j j' (fun v=>ne (Prod.ext rfl v))
  · rw [if_neg (fun v=>eq (p.injective v)),if_neg (fun v=>ne (q.injective v)),pg i i' eq,rule]


theorem row_book {V W A : Type*} [DecidableEq V] [DecidableEq W]
    (G : SimpleGraph V) (H : SimpleGraph W) (lab : V×W→A) (f : A→A→Bool→Bool→Bool)
    (a : A) (c d : Bool) (rule : ∀e,f a a c e=d) (X : Finset V) (nbr : V→Finset W)
    {s t k : ℕ} (top : SimpleGraph.classicalRamsey t k≤X.card)
    (room : ∀v∈X,SimpleGraph.classicalRamsey s k+(t-1)*s≤(nbr v).card)
    (gr : G.CliqueFree k) (gb : Gᶜ.CliqueFree k) (hr : H.CliqueFree k) (hb : Hᶜ.CliqueFree k)
    (same : ∀v∈X,∀w∈nbr v,lab (v,w)=a) :
    ∃e : Fin t×Fin s↪V×W,mono (cellRule (colorOf G) (colorOf H) lab f) d e :=by
  obtain ⟨e,hit,_⟩:=row_book_on_atom G H lab f a c d rule X nbr top room gr gb hr hb same
  exact ⟨e,hit⟩

theorem column_book_on_atom {V W A : Type*} [DecidableEq V] [DecidableEq W]
    (G : SimpleGraph V) (H : SimpleGraph W) (lab : V×W→A) (f : A→A→Bool→Bool→Bool)
    (a : A) (c d : Bool) (rule : ∀e,f a a e c=d) (Y : Finset W) (nbr : W→Finset V)
    {s t k : ℕ} (top : SimpleGraph.classicalRamsey t k≤Y.card)
    (room : ∀w∈Y,SimpleGraph.classicalRamsey s k+(t-1)*s≤(nbr w).card)
    (gr : G.CliqueFree k) (gb : Gᶜ.CliqueFree k) (hr : H.CliqueFree k) (hb : Hᶜ.CliqueFree k)
    (same : ∀w∈Y,∀v∈nbr w,lab (v,w)=a) :
    ∃e : Fin t×Fin s↪V×W,mono (cellRule (colorOf G) (colorOf H) lab f) d e ∧ (∀z,lab (e z)=a) :=by
  obtain ⟨p,q,ph,qg,fill⟩:=book_data H G (fun x=>lab (x.2,x.1)) a c d Y nbr top room hr hb gr gb same
  let e : Fin t×Fin s↪V×W:=⟨fun z=>(q z,p z.1),fun _ _ eq=>q.injective (congrArg Prod.fst eq)⟩
  refine ⟨e,?_,fun z=>fill z.1 z.2⟩
  rintro ⟨i,j⟩ ⟨i',j'⟩ ne
  change gridRule (colorOf G) (colorOf H)
    (f (lab (q (i,j),p i)) (lab (q (i',j'),p i'))) (q (i,j),p i) (q (i',j'),p i')=d
  have l : lab (q (i,j),p i)=a:=fill i j
  have l' : lab (q (i',j'),p i')=a:=fill i' j'
  rw [l,l']
  unfold gridRule
  change (if q (i,j)=q (i',j') then _ else if p i=p i' then colorOf G (q (i,j)) (q (i',j')) else _)=d
  rw [if_neg (fun v=>ne (q.injective v))]
  by_cases eq:i=i'
  · subst i';rw [if_pos rfl];exact qg i j j' (fun v=>ne (Prod.ext rfl v))
  · rw [if_neg (fun v=>eq (p.injective v)),ph i i' eq,rule]


theorem column_book {V W A : Type*} [DecidableEq V] [DecidableEq W]
    (G : SimpleGraph V) (H : SimpleGraph W) (lab : V×W→A) (f : A→A→Bool→Bool→Bool)
    (a : A) (c d : Bool) (rule : ∀e,f a a e c=d) (Y : Finset W) (nbr : W→Finset V)
    {s t k : ℕ} (top : SimpleGraph.classicalRamsey t k≤Y.card)
    (room : ∀w∈Y,SimpleGraph.classicalRamsey s k+(t-1)*s≤(nbr w).card)
    (gr : G.CliqueFree k) (gb : Gᶜ.CliqueFree k) (hr : H.CliqueFree k) (hb : Hᶜ.CliqueFree k)
    (same : ∀w∈Y,∀v∈nbr w,lab (v,w)=a) :
    ∃e : Fin t×Fin s↪V×W,mono (cellRule (colorOf G) (colorOf H) lab f) d e :=by
  obtain ⟨e,hit,_⟩:=column_book_on_atom G H lab f a c d rule Y nbr top room gr gb hr hb same
  exact ⟨e,hit⟩

end Erdos77CellRules

#print axioms Erdos77CellRules.row_book_on_atom
#print axioms Erdos77CellRules.column_book_on_atom
#print axioms Erdos77CellRules.row_book
#print axioms Erdos77CellRules.column_book
