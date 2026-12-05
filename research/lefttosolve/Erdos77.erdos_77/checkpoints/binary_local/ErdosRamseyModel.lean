import ErdosFirstMomentExternal
import RamseyBounds

namespace Erdos77Model

open ProbMethodCombinatorics

private def ofColor {n : ℕ} (c : Fin n→Fin n→Bool) (sym : ∀i j,c i j=c j i) :
    SimpleGraph (Fin n) where
  Adj i j:=i≠j ∧ c i j=true
  symm:=⟨fun i j h=>⟨h.1.symm,(sym j i).trans h.2⟩⟩
  loopless:=⟨fun _ h=>h.1 rfl⟩

/-- The coloring threshold and the native two-graph threshold agree at
every candidate order, including zero and one. -/
theorem coloring_property_iff (n k : ℕ) :
    RamseyProperty n k ↔ SimpleGraph.diagonalRamsey k≤n := by
  classical
  constructor
  · intro every
    apply Nat.sInf_le
    intro G
    let c:Fin n→Fin n→Bool:=fun i j=>decide (G.Adj i j)
    have sym : ∀i j,c i j=c j i := by
      intro i j
      change decide (G.Adj i j)=decide (G.Adj j i)
      rw [G.adj_comm i j]
    obtain ⟨S,size,b,mono⟩:=every c sym
    cases b with
    | false =>
      apply Or.inr
      apply (SimpleGraph.not_cliqueFree_iff_top_isContained k).mp
      apply SimpleGraph.IsNClique.not_cliqueFree (s:=S)
      refine ⟨?_,size⟩
      intro x hx y hy ne
      refine ⟨ne,?_⟩
      intro adj
      have off:=mono x hx y hy ne
      have on:c x y=true:=decide_eq_true adj
      rw [off] at on
      contradiction
    | true =>
      apply Or.inl
      apply (SimpleGraph.not_cliqueFree_iff_top_isContained k).mp
      apply SimpleGraph.IsNClique.not_cliqueFree (s:=S)
      exact ⟨fun x hx y hy ne=>of_decide_eq_true (mono x hx y hy ne),size⟩
  · intro enough c sym
    let G:=ofColor c sym
    have large : SimpleGraph.classicalRamsey k k≤(Finset.univ:Finset (Fin n)).card := by
      simpa only [Finset.card_univ,Fintype.card_fin,SimpleGraph.diagonalRamsey] using enough
    rcases Erdos77Bounds.clique_or_compl_of_classicalRamsey_le_card G k k Finset.univ large with
      ⟨S,_,hit⟩|⟨S,_,hit⟩
    · exact ⟨S,hit.card_eq,true,fun x hx y hy ne=>(hit.isClique hx hy ne).2⟩
    · refine ⟨S,hit.card_eq,false,?_⟩
      intro x hx y hy ne
      have off : ¬G.Adj x y := (hit.isClique hx hy ne).2
      cases h:c x y with
      | false => rfl
      | true => exact (off ⟨ne,h⟩).elim

/-- Exact equality of the minimum in the published coloring
formalization and the pinned FormalConjectures diagonal Ramsey number. -/
theorem ramseyNumber_eq (k : ℕ) :
    ramseyNumber k=SimpleGraph.diagonalRamsey k := by
  apply le_antisymm
  · exact Nat.sInf_le ((coloring_property_iff _ k).mpr (Nat.le_refl _))
  · apply (coloring_property_iff _ k).mp
    exact Nat.sInf_mem (s:={n | RamseyProperty n k}) (exists_ramseyProperty k)

/-- The ordinary alteration criterion, now for the exact canonical
graph threshold. This uses the existing published deletion proof. -/
theorem alteration (m n k : ℕ) (hk : 2≤k) (mn : m≤n)
    (budget : 2*n.choose k≤(n-m)*2^(k.choose 2)) : m<SimpleGraph.diagonalRamsey k := by
  rw [←ramseyNumber_eq]
  exact lt_ramseyNumber_of_alteration m n k hk mn budget

/-- The elementary binomial upper bound transfers through the very
same identification of finite coloring properties. -/
theorem native_central_upper (k : ℕ) : SimpleGraph.diagonalRamsey k≤(k+k).choose k := by
  apply (coloring_property_iff _ k).mp
  intro c sym
  have large : (k+k).choose k≤(Finset.univ:Finset (Fin ((k+k).choose k))).card := by simp
  rcases exists_monochromatic_of_choose_le k k Finset.univ c sym large with
    ⟨S,_,card,mono⟩|⟨S,_,card,mono⟩
  · exact ⟨S,card,true,mono⟩
  · exact ⟨S,card,false,mono⟩

end Erdos77Model

#print axioms Erdos77Model.coloring_property_iff
#print axioms Erdos77Model.ramseyNumber_eq
#print axioms Erdos77Model.alteration
#print axioms Erdos77Model.native_central_upper
