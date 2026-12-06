import Support
import Mathlib.Data.Finset.Sum

namespace Erdos77Modules

open Erdos77Bounds

/-- Every vertex of the outside graph has a single adjacency value on the whole
inside graph. Both internal graphs and all individual outside choices are arbitrary. -/
def attach {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W) (touch : V→Prop) :
    SimpleGraph (V⊕W) where
  Adj
    | .inl x,.inl y => G.Adj x y
    | .inr x,.inr y => H.Adj x y
    | .inl x,.inr _ => touch x
    | .inr _,.inl y => touch y
  symm.symm
    | .inl _,.inl _ => G.adj_symm
    | .inr _,.inr _ => H.adj_symm
    | .inl _,.inr _ | .inr _,.inl _ => id
  loopless.irrefl
    | .inl x => G.loopless.irrefl x
    | .inr x => H.loopless.irrefl x

theorem compl_attach {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W) (touch : V→Prop) :
    (attach G H touch)ᶜ=attach Gᶜ Hᶜ (fun v=>¬touch v) := by
  ext x y
  cases x <;> cases y <;> simp [SimpleGraph.compl_adj,attach]

/-- A replacement with no larger clique number cannot increase the ambient clique
number. The old internal clique can be chosen of the exact size used by any new one. -/
theorem cliqueNum_replace_le {V W U : Type*} [Fintype V] [Fintype W] [Fintype U]
    (G : SimpleGraph V) (H : SimpleGraph W) (K : SimpleGraph U) (touch : V→Prop)
    (cap : K.cliqueNum≤H.cliqueNum) :
    (attach G K touch).cliqueNum≤(attach G H touch).cliqueNum :=by
  classical
  obtain ⟨S,hit⟩:=(attach G K touch).exists_isNClique_cliqueNum
  have inside : K.IsClique S.toRight:=by
    intro a ha b hb ne
    exact hit.isClique (Finset.mem_toRight.mp ha) (Finset.mem_toRight.mp hb)
      (fun eq=>ne (Sum.inr.inj eq))
  obtain ⟨M,whole⟩:=H.exists_isNClique_cliqueNum
  have room : S.toRight.card≤M.card:=by
    rw [whole.card_eq]
    exact inside.card_le_cliqueNum.trans cap
  obtain ⟨A,sub,num⟩:=Finset.exists_subset_card_eq room
  have cross {v : V} (hv : v∈S.toLeft) {a : W} (ha : a∈A) : touch v:=by
    have pos : 0<S.toRight.card:=by
      rw [←num]
      exact Finset.card_pos.mpr ⟨a,ha⟩
    obtain ⟨b,hb⟩:=Finset.card_pos.mp pos
    exact hit.isClique (Finset.mem_toLeft.mp hv) (Finset.mem_toRight.mp hb) (by simp)
  let T:=S.toLeft.disjSum A
  have cl : (attach G H touch).IsClique T:=by
    rintro (a|a) ha (b|b) hb ne
    · exact hit.isClique (Finset.mem_toLeft.mp (Finset.inl_mem_disjSum.mp ha))
        (Finset.mem_toLeft.mp (Finset.inl_mem_disjSum.mp hb))
        (fun eq=>ne (congrArg Sum.inl (Sum.inl.inj eq)))
    · exact cross (Finset.inl_mem_disjSum.mp ha) (Finset.inr_mem_disjSum.mp hb)
    · exact cross (Finset.inl_mem_disjSum.mp hb) (Finset.inr_mem_disjSum.mp ha)
    · exact whole.isClique (sub (Finset.inr_mem_disjSum.mp ha)) (sub (Finset.inr_mem_disjSum.mp hb))
        (fun eq=>ne (congrArg Sum.inr eq))
  calc
    (attach G K touch).cliqueNum=S.card:=hit.card_eq.symm
    _ = S.toLeft.card+S.toRight.card:=S.card_toLeft_add_card_toRight.symm
    _ = T.card:=by rw [show T.card=S.toLeft.card+A.card from Finset.card_disjSum _ _,num]
    _ ≤ _ :=cl.card_le_cliqueNum

private theorem num_lt_of_free {V : Type*} (G : SimpleGraph V) {k : ℕ} (h : G.CliqueFree k) :
    G.cliqueNum<k:=by
  by_contra! le
  obtain ⟨S,hit⟩:=G.exists_isNClique_cliqueNum
  exact (h.mono le) S hit

private theorem free_of_num_lt {V : Type*} [Finite V] (G : SimpleGraph V) {k : ℕ}
    (h : G.cliqueNum<k) : G.CliqueFree k:=by
  intro S hit
  have le:=hit.isClique.card_le_cliqueNum
  rw [hit.card_eq] at le
  exact (Nat.not_lt_of_ge le) h

private theorem order_lt_of_avoids {V : Type*} [Fintype V] (G : SimpleGraph V) {k l : ℕ}
    (red : G.CliqueFree k) (blue : Gᶜ.CliqueFree l) : Fintype.card V<SimpleGraph.classicalRamsey k l:=by
  by_contra! order
  have cut : SimpleGraph.classicalRamsey k l≤(Finset.univ : Finset V).card:=by
    simpa only [Finset.card_univ] using order
  rcases clique_or_compl_of_classicalRamsey_le_card G k l Finset.univ cut with
    ⟨S,_,hit⟩|⟨S,_,hit⟩
  · exact red S hit
  · exact blue S hit

/-- The shortfall of a homogeneous inside graph from its own local Ramsey optimum is
at most the number of missing ambient vertices. Replacement reuses all uniform outside edges. -/
theorem module_order_deficit_le {V W : Type*} [Fintype V] [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W) (touch : V→Prop) (lost : ℕ) {k l : ℕ}
    (critical : SimpleGraph.classicalRamsey k l≤Fintype.card V+Fintype.card W+lost+1)
    (red : (attach G H touch).CliqueFree k) (blue : (attach G H touch)ᶜ.CliqueFree l) :
    SimpleGraph.classicalRamsey (H.cliqueNum+1) (Hᶜ.cliqueNum+1)≤Fintype.card W+lost+1 :=by
  classical
  let N:=Fintype.card W+lost+1
  let R:=SimpleGraph.classicalRamsey (H.cliqueNum+1) (Hᶜ.cliqueNum+1)
  change R≤N
  by_contra! bad
  obtain ⟨K,kr,kb⟩:=exists_ramseyFree_of_lt (n:=N) (k:=H.cliqueNum+1) (l:=Hᶜ.cliqueNum+1) bad
  have rcap : K.cliqueNum≤H.cliqueNum:=Nat.lt_succ_iff.mp (num_lt_of_free K kr)
  have bcap : Kᶜ.cliqueNum≤Hᶜ.cliqueNum:=Nat.lt_succ_iff.mp (num_lt_of_free Kᶜ kb)
  have r := free_of_num_lt (attach G K touch)
    ((cliqueNum_replace_le G H K touch rcap).trans_lt (num_lt_of_free _ red))
  have bm : (attach G K touch)ᶜ.cliqueNum≤(attach G H touch)ᶜ.cliqueNum:=by
    rw [compl_attach,compl_attach]
    exact cliqueNum_replace_le Gᶜ Hᶜ Kᶜ (fun v=>¬touch v) bcap
  have b:=free_of_num_lt (attach G K touch)ᶜ (bm.trans_lt (num_lt_of_free _ blue))
  have contradiction:=order_lt_of_avoids _ r b
  rw [Fintype.card_sum,Fintype.card_fin] at contradiction
  dsimp [N] at contradiction
  omega

/-- Every homogeneous module in a true Ramsey-critical graph is itself of
maximum order for its own two local clique numbers, including off-diagonal
parameters and both possible empty parts. -/
theorem module_is_critical {V W : Type*} [Fintype V] [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W) (touch : V→Prop) {k l : ℕ}
    (critical : SimpleGraph.classicalRamsey k l≤Fintype.card V+Fintype.card W+1)
    (red : (attach G H touch).CliqueFree k) (blue : (attach G H touch)ᶜ.CliqueFree l) :
    SimpleGraph.classicalRamsey (H.cliqueNum+1) (Hᶜ.cliqueNum+1)=Fintype.card W+1 :=by
  have left:=order_lt_of_avoids H
    (free_of_num_lt H (Nat.lt_succ_self _)) (free_of_num_lt Hᶜ (Nat.lt_succ_self _))
  have upper:=module_order_deficit_le G H touch 0 (by simpa only [Nat.add_zero] using critical) red blue
  change Fintype.card W<SimpleGraph.classicalRamsey (H.cliqueNum+1) (Hᶜ.cliqueNum+1) at left
  exact Nat.le_antisymm (by simpa only [Nat.add_zero] using upper) (Nat.succ_le_of_lt left)

end Erdos77Modules

#print axioms Erdos77Modules.compl_attach
#print axioms Erdos77Modules.cliqueNum_replace_le
#print axioms Erdos77Modules.module_order_deficit_le
#print axioms Erdos77Modules.module_is_critical
