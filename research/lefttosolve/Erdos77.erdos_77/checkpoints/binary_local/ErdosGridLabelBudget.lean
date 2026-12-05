import ErdosGridLabels
import RamseyLabelScale

namespace Erdos77Rules

open Finset Erdos77Grid Erdos77Pivot

noncomputable def labelBudget (k r : ℕ) :=SimpleGraph.classicalRamsey r k+(r-1)*r

private theorem pack_in_label {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (k r : ℕ) (red : G.CliqueFree k) (blue : Gᶜ.CliqueFree k)
    (S : Finset V) (space : labelBudget k r≤S.card) (c : Bool) :
    ∃p : Fin r×Fin r↪↥S,∀i,mono (fun x y : ↥S=>colorOf G x.val y.val) c (fun j=>p (i,j)) :=by
  classical
  let D:=G.induce (S:Set V)
  let emb : D ↪g G:=SimpleGraph.Embedding.induce (S:Set V)
  have rd : D.CliqueFree k:=red.comap emb.isContained
  have bl : Dᶜ.CliqueFree k:=blue.comap (SimpleGraph.Embedding.complEquiv emb).isContained
  have other : (shade D c)ᶜ.CliqueFree k:=by cases c <;> simp [shade,rd,bl]
  obtain ⟨F,good,apart⟩:=pack_cliques (shade D c) r k r other univ (by
    intro m hm
    rw [card_univ,Fintype.card_coe]
    have a:=Nat.mul_le_mul_right r (show m≤r-1 by omega)
    exact (Nat.add_le_add_left a _).trans space)
  exact pack_as_embedding D c F (fun i=>(good i).2) apart

private theorem one_fiber {U : Type*} {r : ℕ} (rpos : 0<r) (g : Color U)
    (packed : ∀c,∃p : Fin r×Fin r↪U,∀i,mono g c (fun j=>p (i,j))) :
    ∀c,∃p : Fin r↪U,mono g c p :=by
  intro c
  obtain ⟨q,good⟩:=packed c
  let i : Fin r:=⟨0,rpos⟩
  exact ⟨⟨fun j=>q (i,j),fun _ _ eq=>congrArg Prod.snd (q.injective eq)⟩,good i⟩


/-- Uniform over all seed graphs, vertex label functions and all four-label
truth tables. Budget only one off-diagonal threshold plus the deleted points. -/
theorem grid_of_budget {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    (G : SimpleGraph V) (H : SimpleGraph W) (k q r n : ℕ) (r2 : 2≤r) (qp : 0<q)
    (room : q*labelBudget k r≤n) (left : n≤Fintype.card V) (right : n≤Fintype.card W)
    (gr : G.CliqueFree k) (gb : Gᶜ.CliqueFree k) (hr : H.CliqueFree k) (hb : Hᶜ.CliqueFree k)
    (v : V→Fin q) (w : W→Fin q) (f : Fin q→Fin q→Fin q→Fin q→Bool→Bool→Bool) :
    ∃c,∃e : Fin r×Fin r↪V×W,mono (labeledGrid (colorOf G) (colorOf H) v w f) c e :=by
  classical
  obtain ⟨a,ma⟩:=largest_label v qp
  obtain ⟨b,mb⟩:=largest_label w qp
  let S:=labelCell v a
  let T:=labelCell w b
  let g : Color (↥S):=fun x y=>colorOf G x.val y.val
  let h : Color (↥T):=fun x y=>colorOf H x.val y.val
  have pg:=pack_in_label G k r gr gb S (Nat.le_of_mul_le_mul_left (room.trans (left.trans ma)) qp)
  have ph:=pack_in_label H k r hr hb T (Nat.le_of_mul_le_mul_left (room.trans (right.trans mb)) qp)
  obtain ⟨c,e,chosen⟩:=all_rules g h r r (one_fiber (by omega) g pg)
    (one_fiber (by omega) h ph) (one_fiber (by omega) h ph) pg ph (f a b a b)
  let lift : ↥S×↥T↪V×W:=⟨fun u=>(u.1.val,u.2.val),fun _ _ eq=>
    Prod.ext (Subtype.ext (congrArg Prod.fst eq)) (Subtype.ext (congrArg Prod.snd eq))⟩
  have vl (x : ↥S) : v x.val=a :=(mem_filter.mp x.property).2
  have wl (x : ↥T) : w x.val=b :=(mem_filter.mp x.property).2
  refine ⟨c,e.trans lift,?_⟩
  intro i j ne
  change labeledGrid (colorOf G) (colorOf H) v w f ((e i).1.val,(e i).2.val) ((e j).1.val,(e j).2.val)=c
  unfold labeledGrid
  simp only [vl,wl]
  simpa only [gridRule,g,h,Subtype.ext_iff] using chosen i j ne

/-- On the order N of each input graph, any label-driven doubling with
no monochromatic 2k-clique requires N < q [R(r,k)+(r−1)r]. -/
theorem labels_necessary {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    (G : SimpleGraph V) (H : SimpleGraph W) (k q n : ℕ) (kp : 1≤k) (qp : 0<q)
    (left : n≤Fintype.card V) (right : n≤Fintype.card W)
    (gr : G.CliqueFree k) (gb : Gᶜ.CliqueFree k) (hr : H.CliqueFree k) (hb : Hᶜ.CliqueFree k)
    (v : V→Fin q) (w : W→Fin q) (f : Fin q→Fin q→Fin q→Fin q→Bool→Bool→Bool)
    (avoids : ∀c,¬∃ e : Fin (2*k)↪V×W,mono (labeledGrid (colorOf G) (colorOf H) v w f) c e) :
    n<q*labelBudget k (rootWidth k) :=by
  by_contra! room
  let r:=rootWidth k
  have rr : 2*k≤r*r:=rootWidth_room k
  have size : 2≤r:=by
    by_contra! tiny
    have low : r≤1:=by omega
    have sq : r*r≤1*1:=Nat.mul_le_mul low low
    omega
  obtain ⟨c,e,good⟩:=grid_of_budget G H k q r n size qp room left right gr gb hr hb v w f
  obtain ⟨s⟩:=Function.Embedding.nonempty_of_card_le (α:=Fin (2*k)) (β:=Fin r×Fin r)
    (by simpa only [Fintype.card_fin,Fintype.card_prod] using rr)
  exact avoids c ⟨s.trans e,fun i j ne=>good (s i) (s j) (fun eq=>ne (s.injective eq))⟩

end Erdos77Rules

#print axioms Erdos77Rules.grid_of_budget
#print axioms Erdos77Rules.labels_necessary
