import RamseyGreedyScalar
import Mathlib.Combinatorics.SimpleGraph.Clique

namespace Erdos77Greedy

open Finset SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- If every nonempty induced graph has a vertex retaining at least a
p/q fraction of its order, up to L lost vertices, repeated choices
produce a clique with the stated exact integer threshold. -/
theorem greedy_clique_in (A : Finset V) (p q L : ℕ) (pq : p≤q)
    (select : ∀ S : Finset V,S ⊆ A → S.Nonempty →
      ∃ v∈S,p*S.card≤q*((G.neighborFinset v ∩ S).card+L))
    (k : ℕ) (S : Finset V) (subA : S ⊆ A) (large : q^k*(k*L)<p^k*S.card) :
    ∃ C ⊆ S,G.IsNClique (k+1) C := by
  classical
  induction k generalizing S with
  | zero =>
    have positive : 0<S.card := by
      simpa only [Nat.zero_mul,Nat.pow_zero,Nat.one_mul] using large
    obtain ⟨v,hv⟩ := Finset.card_pos.mp positive
    exact ⟨{v},Finset.singleton_subset_iff.mpr hv,SimpleGraph.isNClique_singleton.mpr rfl⟩
  | succ j ih =>
    have positive : 0<S.card := by
      apply Nat.pos_of_ne_zero
      intro zero
      rw [zero,Nat.mul_zero] at large
      exact Nat.not_lt_zero _ large
    obtain ⟨v,hv,retained⟩ := select S subA (Finset.card_pos.mp positive)
    let T := G.neighborFinset v ∩ S
    have smaller : q^j*(j*L)<p^j*T.card := shrink p q j L S.card T.card pq retained large
    obtain ⟨C,sub,hit⟩ := ih T (fun _ hx => subA (Finset.mem_inter.mp hx).2) smaller
    refine ⟨insert v C, Finset.insert_subset hv (fun x hx => (Finset.mem_inter.mp (sub hx)).2),?_⟩
    exact hit.insert (fun x hx => SimpleGraph.mem_neighborFinset.mp (Finset.mem_inter.mp (sub hx)).1)

theorem greedy_clique (p q L : ℕ) (pq : p≤q)
    (select : ∀ S : Finset V,S.Nonempty →
      ∃ v∈S,p*S.card≤q*((G.neighborFinset v ∩ S).card+L))
    (k : ℕ) (S : Finset V) (large : q^k*(k*L)<p^k*S.card) :
    ∃ C ⊆ S,G.IsNClique (k+1) C :=
  greedy_clique_in G Finset.univ p q L pq (fun A _ => select A) k S (Finset.subset_univ S) large

theorem clique_free_rate_on (A : Finset V) (p q L k : ℕ) (pq : p≤q) (avoid : G.CliqueFree (k+1))
    (select : ∀ S : Finset V,S ⊆ A → S.Nonempty →
      ∃ v∈S,p*S.card≤q*((G.neighborFinset v ∩ S).card+L)) :
    p^k*A.card≤q^k*(k*L) := by
  classical
  apply Nat.le_of_not_gt
  intro large
  obtain ⟨C,_,hit⟩ := greedy_clique_in G A p q L pq select k A (fun _ hx => hx) large
  exact avoid C hit

/-- Any clique avoider bounds the induced-set retention rate. -/
theorem clique_free_rate (p q L k : ℕ) (pq : p≤q) (avoid : G.CliqueFree (k+1))
    (select : ∀ S : Finset V,S.Nonempty →
      ∃ v∈S,p*S.card≤q*((G.neighborFinset v ∩ S).card+L)) :
    p^k*Fintype.card V≤q^k*(k*L) := by
  classical
  apply Nat.le_of_not_gt
  intro large
  obtain ⟨C,_,hit⟩ := greedy_clique G p q L pq select k Finset.univ
    (by simpa only [Finset.card_univ] using large)
  exact avoid C hit

end Erdos77Greedy

#print axioms Erdos77Greedy.greedy_clique_in
#print axioms Erdos77Greedy.greedy_clique
#print axioms Erdos77Greedy.clique_free_rate_on
#print axioms Erdos77Greedy.clique_free_rate
