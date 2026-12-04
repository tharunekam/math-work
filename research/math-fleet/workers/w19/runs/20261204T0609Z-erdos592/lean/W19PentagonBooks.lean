/- SPDX-License-Identifier: Apache-2.0
Countably many individually induced pentagons sharing a single edge,
with all three other vertices disjoint between any two pentagons.
-/
import W19UniversalPentagonRamsey
namespace W19PentagonBooks
open Ordinal Set
universe u
noncomputable section

theorem fresh {V : Type u} [LinearOrder V] [WellFoundedLT V] {γ : Ordinal.{u}}
    (hV : typeLT V=ω^(ω^γ)) (G : SimpleGraph V) (free : G.CliqueFree 3)
    {T S : Set V} (ts : T⊆S) (full : typeLT T=typeLT V)
    (no : ∀ I⊆S,G.IsIndepSet I → typeLT I≠typeLT V) (bad : List V) :
    ∃ W⊆T,typeLT W=typeLT V ∧ ∀ y∈W,∀ x∈bad,y≠x ∧ ¬G.Adj x y := by
  induction bad with
  | nil => exact ⟨T,Subset.rfl,full,by simp⟩
  | cons x xs ih =>
    obtain ⟨W,wt,ord,keep⟩ := ih
    let B := S∩G.neighborSet x
    have low : typeLT B<typeLT V := lt_of_le_of_ne (type_set_le _) (no _ inter_subset_left
      (fun a ha b hb neq => G.isIndepSet_neighborSet_of_triangleFree free x ha.2 hb.2 neq))
    have one : typeLT ({x} : Set V)=1 := by simp [type_fintype]
    have small : typeLT ({x} : Set V)<ω^(ω^γ) := one ▸ one_lt_opow.mpr ⟨one_lt_omega0,opow_ne_zero _ omega0_ne_zero⟩
    have f := W19NeighborhoodPruning.delete_small hV _ (ord.trans hV) B (low.trans_eq hV)
    refine ⟨(W \ B) \ {x},fun _ h => wt h.1.1,
      (W19NeighborhoodPruning.delete_small hV _ f _ small).trans hV.symm,?_⟩
    intro v hv q hq
    rcases List.mem_cons.mp hq with rfl|old
    · exact ⟨fun eq => hv.2 (Set.mem_singleton_iff.mpr eq),fun adj => hv.1.2 ⟨ts (wt hv.1.1),adj⟩⟩
    · exact keep v hv.1.1 q old

def interior {V : Type u} {G : SimpleGraph V} (e : (SimpleGraph.cycleGraph 5) ↪g G) : List V :=
  [e 2,e 3,e 4]

theorem book {V : Type u} [LinearOrder V] [WellFoundedLT V] [Countable V] [Nonempty V]
    {γ : Ordinal.{u}} (nz : γ≠0) (hV : typeLT V=ω^(ω^γ)) (G : SimpleGraph V)
    (free : G.CliqueFree 3) (S : Set V) (full : typeLT S=typeLT V)
    (no : ∀ I⊆S,G.IsIndepSet I → typeLT I≠typeLT V) :
    ∃ a∈S,∃ b∈S,G.Adj a b ∧ ∃ e : ℕ → (SimpleGraph.cycleGraph 5) ↪g G,
      (∀ n,(e n) 0=a ∧ (e n) 1=b ∧ Set.range (e n)⊆S) ∧
      ∀ i j,i<j → ∀ x∈interior (e i),∀ y∈interior (e j),x≠y := by
  classical
  obtain ⟨W,ws,hw,all⟩ := W19PrincipalPentagons.centers nz hV G free S full no
  have yes : ∃ a∈W,∃ b∈W,G.Adj a b := by
    by_contra! missing
    exact no W ws (fun a ha b hb _ => missing a ha b hb) hw
  obtain ⟨a,ha,b,hb,edge⟩ := yes
  obtain ⟨T,ts,ht,cycles⟩ := all a ha b hb edge
  let E := {e : (SimpleGraph.cycleGraph 5) ↪g G // e 0=a ∧ e 1=b ∧ Set.range e⊆S}
  have next (n : ℕ) (past : ∀ i : ℕ, i<n → E) :
      ∃ e : E, ∀ i (hi : i<n), ∀ x∈interior (past i hi).val,∀ y∈interior e.val,x≠y := by
    let bad := (List.finRange n).flatMap (fun i => interior (past i.val i.isLt).val)
    obtain ⟨U,ut,hu,clear⟩ := fresh hV G free ts ht no bad
    have nzU : Nonempty U := (type_ne_zero_iff_nonempty (r := LT.lt)).mp
      (by rw [hu,hV]; exact opow_ne_zero _ omega0_ne_zero)
    obtain ⟨q⟩ := nzU
    obtain ⟨e,ea,eb,eq,es⟩ := cycles q.val (ut q.property)
    refine ⟨⟨e,ea,eb,es⟩,?_⟩
    intro i hi x hx y hy same
    have mem : x∈bad := List.mem_flatMap.mpr ⟨⟨i,hi⟩,List.mem_finRange _,hx⟩
    have far := clear q.val q.property x mem
    change y∈[e 2,e 3,e 4] at hy
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl|rfl|rfl
    · exact far.2 (same ▸ eq ▸ e.map_rel_iff.mpr (show (SimpleGraph.cycleGraph 5).Adj 2 3 by decide))
    · exact far.1 (eq.symm.trans same.symm)
    · exact far.2 (same ▸ eq ▸ e.map_rel_iff.mpr (show (SimpleGraph.cycleGraph 5).Adj 4 3 by decide))
  choose pick safe using next
  let series : ℕ → E := Nat.lt_wfRel.wf.fix pick
  refine ⟨a,ws ha,b,ws hb,edge,fun n => (series n).val,fun n => (series n).property,?_⟩
  intro i j ij
  have eq : series j=pick j (fun k _ => series k) := WellFounded.fix_eq _ _ j
  change ∀ x∈interior (series i).val, ∀ y∈interior (series j).val,x≠y
  rw [eq]
  exact safe j (fun k _ => series k) i ij
end
end W19PentagonBooks
