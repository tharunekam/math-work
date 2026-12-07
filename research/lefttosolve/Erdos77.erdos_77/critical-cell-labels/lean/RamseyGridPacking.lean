import RamseyNativeThreshold
import Mathlib.Data.Fin.Tuple.Basic

namespace Erdos77Grid

open Finset Erdos77Pivot

theorem second_coordinate_lower (k : ℕ) : k≤SimpleGraph.classicalRamsey 2 k := by
  classical
  let n:=SimpleGraph.classicalRamsey 2 k
  let G : SimpleGraph (Fin n):=⊥
  obtain ⟨S,_,hit⟩|⟨S,_,hit⟩ := Erdos77Bounds.clique_or_compl_of_classicalRamsey_le_card
    G 2 k univ (by simp [n])
  · exact (SimpleGraph.cliqueFree_bot (by decide : 2≤2) S hit).elim
  · have bound:=card_le_univ S
    simpa only [hit.card_eq,Fintype.card_fin] using bound

/-- The verified shifted Ramsey superadditivity supplies a linear
off-diagonal gap, even when the other seed is only an independent set. -/
theorem diagonal_order_reserve (k r : ℕ) (rmin : 2≤r) (smaller : r<k) :
    SimpleGraph.classicalRamsey r k+(k-r)*k≤SimpleGraph.diagonalRamsey k :=by
  let s:=k-r
  let l:=k-1
  have join:=classicalRamsey_superadditive (r-1) s l (by omega) (by dsimp only [s];omega)
    (by dsimp only [l];omega)
  have dil:=classicalRamsey_positive_dilation 1 l s (by decide) (by dsimp only [l];omega)
    (by dsimp only [s];omega)
  rw [show l+1=k by dsimp only [l];omega,show r-1+1=r by omega,
    show r-1+s+1=k by dsimp only [s];omega] at join
  rw [show l+1=k by dsimp only [l];omega,Nat.mul_one] at dil
  have cap : s*k≤SimpleGraph.classicalRamsey (s+1) k :=
    (Nat.mul_le_mul_left s (second_coordinate_lower k)).trans dil
  exact (Nat.add_le_add_left cap _).trans join

/-- Greedy packing through the exact finite Ramsey threshold. Each
chosen clique is disjoint from all its predecessors. -/
theorem pack_cliques {V : Type*} [DecidableEq V] (G : SimpleGraph V) (r k m : ℕ)
    (blue : Gᶜ.CliqueFree k) (U : Finset V)
    (room : ∀i<m,SimpleGraph.classicalRamsey r k+i*r≤U.card) :
    ∃ F : Fin m→Finset V,
      (∀i,F i⊆U ∧ G.IsNClique r (F i)) ∧ Pairwise (fun i j=>Disjoint (F i) (F j)) :=by
  classical
  induction m generalizing U with
  | zero => exact ⟨Fin.elim0,fun i=>i.elim0,fun i=>i.elim0⟩
  | succ m ih =>
    have room0 : SimpleGraph.classicalRamsey r k≤U.card := by simpa using room 0 (by omega)
    obtain first|⟨S,_,bad⟩:=Erdos77Bounds.clique_or_compl_of_classicalRamsey_le_card G r k U room0
    · obtain ⟨S,sU,hit⟩:=first
      obtain ⟨F,inside,apart⟩:=ih (U\S) (by
        intro i hi
        have h:=room (i+1) (by omega)
        rw [Nat.succ_mul] at h
        rw [card_sdiff_of_subset sU,hit.card_eq]
        omega)
      refine ⟨Fin.cons S F,?_,?_⟩
      · intro i
        cases i using Fin.cases with
        | zero => exact ⟨sU,hit⟩
        | succ i => exact ⟨(inside i).1.trans sdiff_subset,(inside i).2⟩
      · have dis (i) : Disjoint S (F i) := by
          rw [disjoint_left]
          intro x xs xf
          exact (mem_sdiff.mp ((inside i).1 xf)).2 xs
        intro i j ne
        cases i using Fin.cases with
        | zero =>
          cases j using Fin.cases with
          | zero => exact (ne rfl).elim
          | succ j => exact dis j
        | succ i =>
          cases j using Fin.cases with
          | zero => exact (dis i).symm
          | succ j => exact apart (fun h=>ne (congrArg Fin.succ h))
    · exact (blue S bad).elim

theorem critical_packing {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (k r m : ℕ) (rmin : 2≤r) (smaller : r<k)
    (order : SimpleGraph.diagonalRamsey k-1≤Fintype.card V) (blue : Gᶜ.CliqueFree k)
    (room : ∀i<m,i*r<(k-r)*k) :
    ∃F : Fin m→Finset V,(∀i,G.IsNClique r (F i)) ∧ Pairwise (fun i j=>Disjoint (F i) (F j)) :=by
  classical
  have reserve:=diagonal_order_reserve k r rmin smaller
  obtain ⟨F,members,pair⟩:=pack_cliques G r k m blue univ (by
    intro i hi
    have cap:=room i hi
    rw [card_univ]
    omega)
  exact ⟨F,fun i=>(members i).2,pair⟩

theorem critical_half_packing {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (k : ℕ) (big : 4≤k) (order : SimpleGraph.diagonalRamsey k-1≤Fintype.card V)
    (blue : Gᶜ.CliqueFree k) :
    ∃F : Fin (k-1)→Finset V,(∀i,G.IsNClique (k/2) (F i)) ∧ Pairwise (fun i j=>Disjoint (F i) (F j)) :=by
  apply critical_packing G k (k/2) (k-1) (by omega) (by omega) order blue
  intro i hi
  calc
    i*(k/2)<k*(k/2) := Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
    _ ≤ k*(k-k/2) := Nat.mul_le_mul_left k (by omega)
    _ = _ := Nat.mul_comm _ _

theorem critical_top_clique {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (k : ℕ) (big : 3≤k) (order : SimpleGraph.diagonalRamsey k-1≤Fintype.card V)
    (blue : Gᶜ.CliqueFree k) : ∃S : Finset V,G.IsNClique (k-1) S :=by
  obtain ⟨F,hit,_⟩:=critical_packing G k (k-1) 1 (by omega) (by omega) order blue (by
    intro i one
    rw [show i=0 by omega,Nat.zero_mul,show k-(k-1)=1 by omega,Nat.one_mul]
    omega)
  exact ⟨F 0,hit 0⟩

end Erdos77Grid

#print axioms Erdos77Grid.second_coordinate_lower
#print axioms Erdos77Grid.diagonal_order_reserve
#print axioms Erdos77Grid.pack_cliques
#print axioms Erdos77Grid.critical_packing
#print axioms Erdos77Grid.critical_half_packing
#print axioms Erdos77Grid.critical_top_clique
