import RamseyCellDensity
import ErdosGridRulesNative

namespace Erdos77CellRules

open Finset Erdos77Rules

/-- The table reads two arbitrary labels of grid cells, in addition to the
two factor colors. Equal-coordinate edges retain their factor colors. -/
def cellRule {V W A : Type*} [DecidableEq V] [DecidableEq W] (g : Color V) (h : Color W)
    (lab : V×W→A) (f : A→A→Bool→Bool→Bool) (x y : V×W) : Bool :=
  gridRule g h (f (lab x) (lab y)) x y

theorem points_color {V : Type*} (G : SimpleGraph V) (c : Bool)
    {S : Finset V} {r : ℕ} (cl : (shade G c).IsNClique r S) :
    mono (colorOf G) c (points S cl.card_eq) :=by
  classical
  intro i j ne
  let p:=points S cl.card_eq
  have e:=cl.isClique (points_mem S cl.card_eq i) (points_mem S cl.card_eq j)
    (fun eq=>ne (p.injective eq))
  cases c with
  | true =>
    change G.Adj (p i) (p j) at e
    simpa [colorOf,p] using e
  | false =>
    change Gᶜ.Adj (p i) (p j) at e
    simpa [colorOf,p] using e.2

theorem opposite_free {V : Type*} (G : SimpleGraph V) {k : ℕ}
    (red : G.CliqueFree k) (blue : Gᶜ.CliqueFree k) (c : Bool) : (shade G c)ᶜ.CliqueFree k :=by
  cases c <;> simp [shade,red,blue]

/-- Asymmetric rectangular witness for a color-preserving diagonal table entry. -/
theorem diagonal_rectangle_on_atom {V W A : Type*} [DecidableEq V] [DecidableEq W]
    (G : SimpleGraph V) (H : SimpleGraph W) (lab : V×W→A)
    (f : A→A→Bool→Bool→Bool) (a : A) (c : Bool) (fixed : f a a c c=c)
    (X : Finset V) (Y : Finset W) (nbr : W→Finset V)
    {t s k C L B : ℕ} (ht : t≤C) (hC : C≤L) (rowR : SimpleGraph.classicalRamsey t k≤C)
    (colR : SimpleGraph.classicalRamsey s k≤B)
    (gr : G.CliqueFree k) (gb : Gᶜ.CliqueFree k) (hr : H.CliqueFree k) (hb : Hᶜ.CliqueFree k)
    (inside : ∀w∈Y,nbr w⊆X) (same : ∀w∈Y,∀v∈nbr w,lab (v,w)=a)
    (large : ∀w∈Y,L≤(nbr w).card)
    (mass : (B-1)*(X.card.choose t)*(C.choose t)<Y.card*L.choose t) :
    ∃e : Fin t×Fin s↪V×W,mono (cellRule (colorOf G) (colorOf H) lab f) c e ∧ (∀z,lab (e z)=a) :=by
  classical
  obtain ⟨E,_,eg,many⟩:=clique_with_many_columns (shade G c) X Y nbr ht hC rowR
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
    refine ⟨e,?_,fun z=>fill z.1 z.2⟩
    rintro ⟨i,j⟩ ⟨i',j'⟩ ne
    change gridRule (colorOf G) (colorOf H) (f (lab (p i,q j)) (lab (p i',q j'))) (p i,q j) (p i',q j')=c
    rw [fill,fill]
    unfold gridRule
    change (if p i=p i' then colorOf H (q j) (q j') else if q j=q j' then colorOf G (p i) (p i') else _)=c
    by_cases first:i=i'
    · subst i'
      rw [if_pos rfl]
      exact qh j j' (fun z=>ne (Prod.ext rfl z))
    · rw [if_neg (fun z=>first (p.injective z))]
      by_cases second:j=j'
      · subst j';rw [if_pos rfl];exact pg i i' first
      · rw [if_neg (fun z=>second (q.injective z)),pg i i' first,qh j j' second,fixed]
  · exact ((opposite_free H hr hb c) D bad).elim


theorem diagonal_rectangle {V W A : Type*} [DecidableEq V] [DecidableEq W]
    (G : SimpleGraph V) (H : SimpleGraph W) (lab : V×W→A)
    (f : A→A→Bool→Bool→Bool) (a : A) (c : Bool) (fixed : f a a c c=c)
    (X : Finset V) (Y : Finset W) (nbr : W→Finset V)
    {t s k C L B : ℕ} (ht : t≤C) (hC : C≤L) (rowR : SimpleGraph.classicalRamsey t k≤C)
    (colR : SimpleGraph.classicalRamsey s k≤B)
    (gr : G.CliqueFree k) (gb : Gᶜ.CliqueFree k) (hr : H.CliqueFree k) (hb : Hᶜ.CliqueFree k)
    (inside : ∀w∈Y,nbr w⊆X) (same : ∀w∈Y,∀v∈nbr w,lab (v,w)=a)
    (large : ∀w∈Y,L≤(nbr w).card)
    (mass : (B-1)*(X.card.choose t)*(C.choose t)<Y.card*L.choose t) :
    ∃e : Fin t×Fin s↪V×W,mono (cellRule (colorOf G) (colorOf H) lab f) c e :=by
  obtain ⟨e,hit,_⟩:=diagonal_rectangle_on_atom G H lab f a c fixed X Y nbr ht hC rowR colR gr gb hr hb inside same large mass
  exact ⟨e,hit⟩

/-- Greedy fibers may use different allowed sets at every index. -/
theorem disjoint_from_fibers {V : Type*} [DecidableEq V] (G : SimpleGraph V) (s k m : ℕ)
    (other : Gᶜ.CliqueFree k) (U : Fin m→Finset V)
    (room : ∀i,SimpleGraph.classicalRamsey s k+(m-1)*s≤(U i).card) :
    ∃F : Fin m→Finset V,(∀i,F i⊆U i ∧ G.IsNClique s (F i)) ∧
      Pairwise (fun i j=>Disjoint (F i) (F j)) :=by
  classical
  induction m with
  | zero => exact ⟨Fin.elim0,(fun i => Fin.elim0 i),fun i=>Fin.elim0 i⟩
  | succ m ih =>
    have base : SimpleGraph.classicalRamsey s k≤(U 0).card:=by have z:=room 0;omega
    obtain ⟨E,sub,good⟩|⟨E,_,bad⟩:=Erdos77Bounds.clique_or_compl_of_classicalRamsey_le_card G s k (U 0) base
    · let tail:=fun i : Fin m=>U i.succ \ E
      obtain ⟨F,holds,apart⟩:=ih tail (by
        intro i
        have r:=room i.succ
        have free:=card_le_card_sdiff_add_card (s:=U i.succ) (t:=E)
        rw [good.card_eq] at free
        have mpos:=i.isLt
        have decomp : m*s=(m-1)*s+s:=by
          rw [←Nat.succ_mul,show (m-1).succ=m by omega]
        change SimpleGraph.classicalRamsey s k+(m-1)*s≤(U i.succ \ E).card
        simp only [Nat.add_sub_cancel] at r
        omega)
      refine ⟨Fin.cons E F,?_,?_⟩
      · intro i
        cases i using Fin.cases with
        | zero => exact ⟨sub,good⟩
        | succ i => exact ⟨(holds i).1.trans sdiff_subset,(holds i).2⟩
      · have dis (i) : Disjoint E (F i) :=by
          apply disjoint_left.mpr
          intro x hx he
          exact (mem_sdiff.mp ((holds i).1 he)).2 hx
        intro i j ne
        cases i using Fin.cases with
        | zero =>
          cases j using Fin.cases with
          | zero => exact (ne rfl).elim
          | succ j => exact dis j
        | succ i =>
          cases j using Fin.cases with
          | zero => exact (dis i).symm
          | succ j => exact apart (fun eq=>ne (congrArg Fin.succ eq))
    · exact (other E bad).elim

end Erdos77CellRules

#print axioms Erdos77CellRules.points_color
#print axioms Erdos77CellRules.diagonal_rectangle_on_atom
#print axioms Erdos77CellRules.diagonal_rectangle
#print axioms Erdos77CellRules.disjoint_from_fibers
