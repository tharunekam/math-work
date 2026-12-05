import ErdosGridDensePacking
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace Erdos77Rules

open Finset Erdos77Grid Erdos77Pivot

noncomputable def labelCell {V : Type*} [Fintype V] {q : ℕ} (lab : V→Fin q) (i : Fin q) : Finset V :=by
  classical
  exact univ.filter (fun v=>lab v=i)

theorem largest_label {V : Type*} [Fintype V] {q : ℕ} (lab : V→Fin q) (positive : 0<q) :
    ∃i : Fin q,Fintype.card V≤q*(labelCell lab i).card :=by
  classical
  have inhabited : (univ : Finset (Fin q)).Nonempty:=⟨⟨0,positive⟩,mem_univ _⟩
  obtain ⟨i,_,best⟩:=exists_max_image univ (fun i=>(labelCell lab i).card) inhabited
  refine ⟨i,?_⟩
  have partition : Fintype.card V=∑j,(labelCell lab j).card :=by
    simpa only [labelCell,card_univ] using
      (card_eq_sum_card_fiberwise (s:=(univ:Finset V)) (t:=(univ:Finset (Fin q)))
        (f:=lab) (fun _ _=>mem_univ _))
  have sum:=sum_le_sum (s:=univ) (fun j hj=>best j hj)
  simpa only [←partition,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using sum

/-- An arbitrary label class of size at least N/q in a critical seed
contains r disjoint r-cliques in each color as soon as 4qr≤k. -/
theorem label_class_packing {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (k q r n : ℕ) (r2 : 2≤r) (qpos : 0<q) (scale : 4*q*r≤k)
    (crit : SimpleGraph.diagonalRamsey k-1≤n) (many : n≤q*Fintype.card V) (blue : Gᶜ.CliqueFree k) :
    ∃F : Fin r→Finset V,(∀i,G.IsNClique r (F i)) ∧ Pairwise (fun i j=>Disjoint (F i) (F j)) :=by
  classical
  let z:=Fintype.card V
  have single : 4*r≤k :=by
    have h:=Nat.mul_le_mul (show 1≤q from qpos) (Nat.le_refl r)
    nlinarith only [scale,h]
  have grow : 2*q*(r-1)+1≤k :=by
    have le:=Nat.mul_le_mul_left (2*q) (Nat.sub_le r 1)
    have plenty:=Nat.mul_le_mul (show 1≤q from qpos) r2
    nlinarith only [le,scale,plenty]
  have doubleR:=classicalRamsey_positive_dilation (r-1) (k-1) (2*q) (by omega) (by omega) (by omega)
  rw [show r-1+1=r by omega,show k-1+1=k by omega] at doubleR
  have bound:=doubleR.trans (left_index_mono (k:=k) grow)
  change (2*q)*SimpleGraph.classicalRamsey r k≤SimpleGraph.diagonalRamsey k at bound
  have reserve:=diagonal_order_reserve k r r2 (by omega)
  have Rpos : 1≤SimpleGraph.classicalRamsey r k :=
    (show 1≤k by omega).trans ((second_coordinate_lower k).trans (left_index_mono r2))
  have ar : 2*q*r*r≤n :=by
    have a : 2*q*r≤k:=by nlinarith only [scale,Nat.zero_le (q*r)]
    have b:r≤k-r:=by omega
    have h:=Nat.mul_le_mul a b
    have zle:(k-r)*k≤n:=by omega
    nlinarith only [h,zle]
  change n≤q*z at many
  have cap : 2*r*r≤z :=by
    apply Nat.le_of_mul_le_mul_left (c:=q) _ qpos
    nlinarith only [ar,many]
  have low : 2*SimpleGraph.classicalRamsey r k≤z+1 :=by
    by_contra bad
    have h:=Nat.mul_le_mul_left q (show z+2≤2*SimpleGraph.classicalRamsey r k by omega)
    have b : 2*q*SimpleGraph.classicalRamsey r k≤n+1 :=by omega
    nlinarith only [h,b,many,qpos]
  rw [Nat.mul_assoc] at cap
  obtain ⟨F,good,apart⟩:=pack_cliques G r k r blue univ (by
    intro i hi
    rw [card_univ]
    have less:=Nat.mul_lt_mul_of_pos_right hi (by omega : 0<r)
    change _≤z
    omega)
  exact ⟨F,fun i=>(good i).2,apart⟩

def labeledGrid {V W A B : Type*} [DecidableEq V] [DecidableEq W]
    (g : Color V) (h : Color W) (labels : V→A) (labels' : W→B)
    (f : A→B→A→B→Bool→Bool→Bool) (x y : V×W) :=
  gridRule g h (f (labels x.1) (labels' x.2) (labels y.1) (labels' y.2)) x y

private theorem within_largest {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (k q r n : ℕ) (r2 : 2≤r) (qp : 0<q) (scale : 4*q*r≤k)
    (crit : SimpleGraph.diagonalRamsey k-1≤n) (red : G.CliqueFree k) (blue : Gᶜ.CliqueFree k)
    (S : Finset V) (many : n≤q*S.card) (c : Bool) :
    ∃p : Fin r×Fin r↪↥S,∀i,mono (fun x y : ↥S=>colorOf G x.val y.val) c (fun j=>p (i,j)) :=by
  classical
  let D:=G.induce (S:Set V)
  let emb : D ↪g G:=SimpleGraph.Embedding.induce (S:Set V)
  have rd : D.CliqueFree k:=red.comap emb.isContained
  have bl : Dᶜ.CliqueFree k:=blue.comap (SimpleGraph.Embedding.complEquiv emb).isContained
  have other : (shade D c)ᶜ.CliqueFree k:=by cases c <;> simp [shade,rd,bl]
  obtain ⟨F,hit,apart⟩:=label_class_packing (shade D c) k q r n r2 qp scale crit
    (by simpa only [Fintype.card_coe] using many) other
  exact pack_as_embedding D c F hit apart

private theorem first_fiber {U : Type*} {r : ℕ} (rpos : 0<r) (g : Color U)
    (packed : ∀c,∃p : Fin r×Fin r↪U,∀i,mono g c (fun j=>p (i,j))) :
    ∀c,∃p : Fin r↪U,mono g c p :=by
  intro c
  obtain ⟨q,good⟩:=packed c
  let i : Fin r:=⟨0,rpos⟩
  exact ⟨⟨fun j=>q (i,j),fun _ _ eq=>congrArg Prod.snd (q.injective eq)⟩,good i⟩

/-- Endpoint labels may be chosen after seeing both factor colorings.
The cross-pair truth table may depend arbitrarily on all four labels.
Every such coloring has a monochromatic r²-clique when 4qr≤k. -/
theorem labeled_critical_grid {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    (G : SimpleGraph V) (H : SimpleGraph W) (k q r n : ℕ) (r2 : 2≤r) (qp : 0<q)
    (scale : 4*q*r≤k) (crit : SimpleGraph.diagonalRamsey k-1≤n)
    (left : n≤Fintype.card V) (right : n≤Fintype.card W)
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
  have pg:=within_largest G k q r n r2 qp scale crit gr gb S (left.trans ma)
  have ph:=within_largest H k q r n r2 qp scale crit hr hb T (right.trans mb)
  obtain ⟨c,e,chosen⟩:=all_rules g h r r (first_fiber (by omega) g pg)
    (first_fiber (by omega) h ph) (first_fiber (by omega) h ph) pg ph (f a b a b)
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

/-- In particular a product with q coordinate labels cannot solve the
doubling step when 64q²≤k. Thus any successful such product needs
strictly more than sqrt(k)/8 factor-vertex labels. -/
theorem too_few_labels {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    (G : SimpleGraph V) (H : SimpleGraph W) (k q n : ℕ) (qp : 0<q) (scale : 64*q^2≤k)
    (crit : SimpleGraph.diagonalRamsey k-1≤n) (left : n≤Fintype.card V) (right : n≤Fintype.card W)
    (gr : G.CliqueFree k) (gb : Gᶜ.CliqueFree k) (hr : H.CliqueFree k) (hb : Hᶜ.CliqueFree k)
    (v : V→Fin q) (w : W→Fin q) (f : Fin q→Fin q→Fin q→Fin q→Bool→Bool→Bool) :
    ∃c,∃e : Fin (2*k)↪V×W,mono (labeledGrid (colorOf G) (colorOf H) v w f) c e :=by
  let r:=k/(4*q)
  have dn : 0<4*q:=by omega
  have low : 16*q≤r:=by apply (Nat.le_div_iff_mul_le dn).2;nlinarith only [scale]
  have raw:=Nat.div_mul_le_self k (4*q)
  change r*(4*q)≤k at raw
  have small : 4*q*r≤k:=by nlinarith only [raw]
  have r2 : 2≤r:=by omega
  have line : k<4*q*(r+1) :=by
    have a:=Nat.mod_add_div k (4*q)
    have b:=Nat.mod_lt k dn
    change k%(4*q)+4*q*r=k at a
    nlinarith only [a,b]
  have qr : q≤q*r:=by have h:=Nat.mul_le_mul_left q (show 1≤r by omega);simpa using h
  have sectors : 2*k≤r*r:=by
    have h:=Nat.mul_le_mul_right r low
    nlinarith only [h,line,qr]
  obtain ⟨c,e,good⟩:=labeled_critical_grid G H k q r n r2 qp small crit left right gr gb hr hb v w f
  obtain ⟨sub⟩:=Function.Embedding.nonempty_of_card_le (α:=Fin (2*k)) (β:=Fin r×Fin r)
    (by simpa only [Fintype.card_fin,Fintype.card_prod] using sectors)
  exact ⟨c,sub.trans e,fun i j ne=>good (sub i) (sub j) (fun eq=>ne (sub.injective eq))⟩

end Erdos77Rules

#print axioms Erdos77Rules.largest_label
#print axioms Erdos77Rules.label_class_packing
#print axioms Erdos77Rules.labeled_critical_grid
#print axioms Erdos77Rules.too_few_labels
