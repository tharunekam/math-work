import ErdosGridTilings
import Mathlib.Combinatorics.SimpleGraph.Extremal.Turan

namespace Erdos77Rules

open Finset
open scoped Sym2

private def fiber {A I U : Type*} (e : A×I↪U) (a : A) : I↪U :=
  ⟨fun i=>e (a,i),fun _ _ eq=>congrArg Prod.snd (e.injective eq)⟩

/-- Distinct tiles have disjoint unordered pair sets. -/
private def edgeSlots {A I U : Type*} (e : A×I↪U) : A×Sym2 I↪Sym2 U :=
  ⟨fun z=>(fiber e z.1).sym2Map z.2,by
    rintro ⟨a,x⟩ ⟨b,y⟩ eq
    have same : a=b :=by
      induction x using Sym2.inductionOn with
      | _ i j =>
        induction y using Sym2.inductionOn with
        | _ k l =>
          change s(e (a,i),e (a,j))=s(e (b,k),e (b,l)) at eq
          rcases Sym2.eq_iff.mp eq with ⟨u,_⟩|⟨u,_⟩ <;> exact congrArg Prod.fst (e.injective u)
    subst b
    exact Prod.ext rfl ((fiber e a).sym2Map.injective eq)⟩

/-- A direct missing-edge form of the numeric Turán bound. -/
theorem missing_edges_turan {I : Type*} [Fintype I] [DecidableEq I]
    (G : SimpleGraph I) [DecidableRel G.Adj] (p : ℕ) (positive : 0<p)
    (free : G.CliqueFree (p+1)) :
    (Fintype.card I)^2≤p*Fintype.card I+2*p*((⊤:SimpleGraph I)\G).edgeFinset.card :=by
  classical
  let n:=Fintype.card I
  let E:=G.edgeFinset.card
  let D:=((⊤:SimpleGraph I)\G).edgeFinset.card
  have maxE : E≤(SimpleGraph.turanGraph n p).edgeFinset.card :=by
    rw [SimpleGraph.card_edgeFinset_turanGraph]
    exact free.card_edgeFinset_le
  have cap : 2*p*E≤(p-1)*n^2 :=
    (Nat.mul_le_mul_left _ maxE).trans SimpleGraph.mul_card_edgeFinset_turanGraph_le
  have split : D+E=n.choose 2 :=by
    dsimp only [D,E,n]
    rw [SimpleGraph.edgeFinset_sdiff,card_sdiff_of_subset (SimpleGraph.edgeFinset_mono le_top),
      SimpleGraph.card_edgeFinset_top_eq_card_choose_two,Nat.sub_add_cancel G.card_edgeFinset_le_card_choose_two]
  have pairs : 2*n.choose 2+n=n^2 :=by
    rw [Nat.choose_two_right,Nat.mul_comm 2 _,Nat.div_mul_cancel (Nat.even_mul_pred_self n).two_dvd]
    cases n with
    | zero => decide
    | succ n => simp only [Nat.succ_sub_one];ring
  have rhs : n^2+(p-1)*n^2=p*n^2 :=by
    calc
      _ = (p-1)*n^2+n^2 := Nat.add_comm _ _
      _ = (p-1+1)*n^2 := (Nat.succ_mul _ _).symm
      _ = _ := by rw [show p-1+1=p by omega]
  have aux : n^2+2*p*E≤p*n+2*p*D+2*p*E :=by
    calc
      _ ≤ n^2+(p-1)*n^2 := Nat.add_le_add_left cap _
      _ = p*n^2 := rhs
      _ = p*(2*(D+E)+n) :=by rw [split,pairs]
      _ = _ :=by ring
  change n^2≤p*n+2*p*D
  omega

def changeGraph {U : Type*} (O J : SimpleGraph U) := (O\J)⊔(J\O)

/-- Edge changes counted inside vertex-disjoint monochromatic tiles
are a subset of the distinct recolored edges in the whole graph. -/
theorem total_tile_edits {A I U : Type*} [Fintype A] [Fintype I] [Fintype U]
    [DecidableEq I] [DecidableEq U] (e : A×I↪U) (O J : SimpleGraph U) (c : Bool)
    [DecidableRel (changeGraph O J).Adj] (p : ℕ) (positive : 0<p)
    (old : ∀a i j,i≠j→(shade O c).Adj (e (a,i)) (e (a,j)))
    (free : (shade J c).CliqueFree (p+1)) :
    Fintype.card A*(Fintype.card I)^2 ≤ Fintype.card A*(p*Fintype.card I)+
      2*p*(changeGraph O J).edgeFinset.card :=by
  classical
  let retained (a : A):=(shade J c).comap (fiber e a)
  let M (a : A):=((⊤ : SimpleGraph I)\retained a).edgeFinset
  let bound:=(changeGraph O J).edgeFinset
  have part {a : A} {x : Sym2 I} (hx:x∈M a) : edgeSlots e (a,x)∈bound :=by
    induction x using Sym2.inductionOn with
    | _ u v =>
      have h : u≠v ∧ ¬(shade J c).Adj (e (a,u)) (e (a,v)) := (SimpleGraph.mem_edgeFinset.mp hx)
      have ne : e (a,u)≠e (a,v) :=fun eq=>h.1 (congrArg Prod.snd (e.injective eq))
      have yes:=old a u v h.1
      apply SimpleGraph.mem_edgeFinset.mpr
      change (O.Adj _ _ ∧ ¬J.Adj _ _) ∨ (J.Adj _ _ ∧ ¬O.Adj _ _)
      cases c with
      | true => exact Or.inl ⟨yes,h.2⟩
      | false =>
        have no : ¬O.Adj (e (a,u)) (e (a,v)) :=yes.2
        exact Or.inr ⟨by by_contra bad;exact h.2 ⟨ne,bad⟩,no⟩
  let send (x : Σa : A,↥(M a)) : ↥bound:=⟨edgeSlots e (x.1,x.2.val),part x.2.property⟩
  have inj : Function.Injective send :=by
    rintro ⟨a,x⟩ ⟨b,y⟩ eq
    have same : (a,x.val)=(b,y.val):=(edgeSlots e).injective (congrArg Subtype.val eq)
    have tags : a=b:=congrArg Prod.fst same
    subst b
    exact congrArg (fun z : ↥(M a)=>Sigma.mk a z) (Subtype.ext (congrArg Prod.snd same))
  have all : (∑a,(M a).card)≤bound.card :=by
    simpa only [Fintype.card_sigma,Fintype.card_coe] using Fintype.card_le_of_injective send inj
  have each (a : A) : (Fintype.card I)^2≤p*Fintype.card I+2*p*(M a).card :=by
    have restricted : (retained a).CliqueFree (p+1) :=
      free.comap (SimpleGraph.Embedding.comap (fiber e a) (shade J c)).isContained
    exact missing_edges_turan (retained a) p positive restricted
  have sum : Fintype.card A*(Fintype.card I)^2≤Fintype.card A*(p*Fintype.card I)+2*p*(∑a,(M a).card) :=by
    simpa only [sum_add_distrib,←mul_sum,sum_const,card_univ,nsmul_eq_mul] using
      (sum_le_sum (s:=univ) (fun a _=>each a))
  exact sum.trans (Nat.add_le_add_left (Nat.mul_le_mul_left (2*p) all) _)

noncomputable def editCount {U : Type*} [Fintype U] (O J : SimpleGraph U) : ℕ :=by
  classical
  exact (changeGraph O J).edgeFinset.card

theorem critical_product_edit_bound {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    (G : SimpleGraph V) (H : SimpleGraph W) (k n : ℕ) (big : 4≤k)
    (critical : SimpleGraph.diagonalRamsey k-1≤n) (left : n≤Fintype.card V) (right : n≤Fintype.card W)
    (gr : G.CliqueFree k) (gb : Gᶜ.CliqueFree k) (hr : H.CliqueFree k) (hb : Hᶜ.CliqueFree k)
    (f : Bool→Bool→Bool) (J : SimpleGraph (V×W)) (jr : J.CliqueFree (2*k)) (jb : Jᶜ.CliqueFree (2*k)) :
    let r:=k/2
    let m:=n/(2*r)
    let p:=2*k-1
    m^2*(r^2)^2≤m^2*(p*r^2)+2*p*editCount (gridGraph G H f) J :=by
  classical
  let r:=k/2
  let m:=n/(2*r)
  let p:=2*k-1
  obtain ⟨c,e,good⟩:=critical_grid_tiling G H k n big critical left right gr gb hr hb f
  have old (a : Fin m×Fin m) (i j : Fin r×Fin r) (ne:i≠j) :
      (shade (gridGraph G H f) c).Adj (e (a,i)) (e (a,j)) :=by
    have distinct : e (a,i)≠e (a,j) :=fun eq=>ne (congrArg Prod.snd (e.injective eq))
    have hex:=good a i j ne
    cases c with
    | true => exact ⟨distinct,hex⟩
    | false =>
      refine ⟨distinct,?_⟩
      intro redEdge
      have t : gridRule (colorOf G) (colorOf H) f (e (a,i)) (e (a,j))=true:=redEdge.2
      rw [hex] at t
      contradiction
  have free : (shade J c).CliqueFree (p+1) :=by
    rw [show p+1=2*k by dsimp only [p];omega]
    cases c <;> first | exact jr | exact jb
  have raw:=total_tile_edits e (gridGraph G H f) J c p (by dsimp only [p];omega) old free
  simpa only [Fintype.card_prod,Fintype.card_fin,←pow_two,editCount] using raw

private theorem robust_arithmetic {k n e : ℕ} (big : 32≤k)
    (room : k/2≤n/(2*(k/2)))
    (estimate : let r:=k/2;let m:=n/(2*r);let p:=2*k-1;
      m^2*(r^2)^2≤m^2*(p*r^2)+2*p*e) : k*n^2≤1152*e :=by
  let r:=k/2
  let m:=n/(2*r)
  let p:=2*k-1
  change m^2*(r^2)^2≤m^2*(p*r^2)+2*p*e at estimate
  have rsize : 16≤r :=by dsimp only [r];omega
  have ksize : k≤3*r :=by dsimp only [r];omega
  have psize : p≤2*k :=by dsimp only [p];omega
  have twice : 2*p≤r^2 :=by
    have temp:=Nat.mul_le_mul_right r (show 16≤r from rsize)
    nlinarith only [temp,ksize,psize]
  have squeezed : m^2*(r^2)^2≤4*p*e :=by
    have bound:=Nat.mul_le_mul_left (m^2*r^2) twice
    nlinarith only [estimate,bound]
  have div : n<(m+1)*(2*r) :=by
    have a:=Nat.mod_add_div n (2*r)
    have b:=Nat.mod_lt n (by omega : 0<2*r)
    change n%(2*r)+(2*r)*m=n at a
    nlinarith only [a,b]
  have mpos : 1≤m :=by change r≤m at room;omega
  have area : n≤4*m*r :=by
    have extra:=Nat.mul_le_mul_right r mpos
    nlinarith only [div,extra]
  have bounds:=Nat.mul_le_mul (Nat.pow_le_pow_left area 2) (Nat.pow_le_pow_left ksize 2)
  have c:=Nat.mul_le_mul_left 144 squeezed
  have cost:=Nat.mul_le_mul_right (576*e) psize
  apply Nat.le_of_mul_le_mul_left (c:=k) _ (by omega)
  nlinarith only [bounds,c,cost]

/-- Any recoloring that makes such an actual product avoid both 2k-cliques
must change at least k*N²/1152 distinct unordered pairs (k≥32). -/
theorem critical_product_recoloring_cost {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] (G : SimpleGraph V) (H : SimpleGraph W) (k n : ℕ) (big : 32≤k)
    (critical : SimpleGraph.diagonalRamsey k-1≤n) (left : n≤Fintype.card V) (right : n≤Fintype.card W)
    (gr : G.CliqueFree k) (gb : Gᶜ.CliqueFree k) (hr : H.CliqueFree k) (hb : Hᶜ.CliqueFree k)
    (f : Bool→Bool→Bool) (J : SimpleGraph (V×W)) (jr : J.CliqueFree (2*k)) (jb : Jᶜ.CliqueFree (2*k)) :
    k*n^2≤1152*editCount (gridGraph G H f) J :=
  robust_arithmetic big (Erdos77Grid.half_blocks_exist k n (by omega) critical)
    (critical_product_edit_bound G H k n (by omega) critical left right gr gb hr hb f J jr jb)

end Erdos77Rules

#print axioms Erdos77Rules.missing_edges_turan
#print axioms Erdos77Rules.total_tile_edits
#print axioms Erdos77Rules.critical_product_edit_bound
#print axioms Erdos77Rules.critical_product_recoloring_cost
