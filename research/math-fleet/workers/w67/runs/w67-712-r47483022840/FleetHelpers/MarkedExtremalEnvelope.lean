import FleetHelpers.MarkedDeletionSum

namespace FleetHelpers.MarkedExtremalEnvelope

open Finset FleetHelpers.PairStarRestoration FleetHelpers.VertexDeletion FleetHelpers.MarkedDeletionSum
open scoped BigOperators

/-- Edges of a labelled uniform family containing the marked face. -/
def containing {V : Type*} [DecidableEq V] (F : Finset (Finset V)) (S : Finset V) :=
  F.filter (fun T => S ⊆ T)

/-- For any rank and marked face, every edge containing that face occurs in exactly
the one-vertex deletions outside the edge. Deletions at marked vertices contribute zero. -/
theorem faceDeletionIdentity {n r : Nat} (F : Finset (Finset (Fin (n+1))))
    (u : F.IsUniform r) (S : Finset (Fin (n+1))) :
    (∑ v : Fin (n+1),(containing (without F v) S).card)=(containing F S).card*(n+1-r) := by
  classical
  have uniform : (containing F S).IsUniform r := fun _ h => u _ (mem_filter.mp h).1
  have each (v : Fin (n+1)) : containing (without F v) S=(containing F S).filter (fun T => v∉T) := by
    ext T
    simp [containing,without,and_left_comm,and_comm]
  simp_rw [each,←card_eraseVertex _ _ uniform]
  exact sum_deletions (containing F S) uniform

theorem coedgeDeletionIdentity {n r : Nat} (F : Finset (Finset (Fin (n+1))))
    (u : F.IsUniform r) (a b : Fin (n+1)) :
    (∑ v : Fin (n+1),(coedges (without F v) a b).card)=(coedges F a b).card*(n+1-r) := by
  classical
  have pair (G : Finset (Finset (Fin (n+1)))) : containing G {a,b}=coedges G a b := by
    ext T
    simp [containing,coedges,Finset.insert_subset_iff]
  simpa only [pair] using faceDeletionIdentity F u {a,b}

/-- Extremal number with prescribed codegree at the designated pair. -/
noncomputable def prescribedAt {n : Nat} (a b : Fin n) (c : Nat) :=
  Hypergraph.extremalNumber n 3 (fun F =>
    ¬F.ContainsCompleteHypergraph 3 4 ∧ (coedges F a b).card=c)

theorem witnessBound {n : Nat} (F : Finset (Finset (Fin n))) (u : F.IsUniform 3)
    (safe : ¬F.ContainsCompleteHypergraph 3 4) (a b : Fin n) :
    F.card≤prescribedAt a b (coedges F a b).card := by
  classical
  unfold prescribedAt Hypergraph.extremalNumber
  apply Finset.le_sup (f:=Finset.card)
  simp only [Finset.mem_filter]
  exact ⟨mem_powerset.mpr (fun _ h => mem_powersetCard.mpr
    ⟨subset_univ _,u _ h⟩),safe,by trivial⟩

theorem ordinaryBound {n : Nat} (F : Finset (Finset (Fin n))) (u : F.IsUniform 3)
    (safe : ¬F.ContainsCompleteHypergraph 3 4) : F.card≤Hypergraph.cliqueExtremalNumber n 3 4 := by
  classical
  unfold Hypergraph.cliqueExtremalNumber Hypergraph.extremalNumber
  apply Finset.le_sup (f:=Finset.card)
  simp only [Finset.mem_filter]
  exact ⟨mem_powerset.mpr (fun _ h => mem_powersetCard.mpr
    ⟨subset_univ _,u _ h⟩),safe⟩

/-- Transfer the complete marked-pair curve from order n to order n+1. -/
theorem envelope {n : Nat} (a b : Fin (n+1)) (ab : a≠b) (c : Nat) (M : Nat → Nat)
    (old : ∀ (i j : Fin n),i≠j → ∀ k,prescribedAt i j k≤M k) :
    prescribedAt a b c*(n+1-3)≤2*Hypergraph.cliqueExtremalNumber n 3 4+
      c*M (c-1)+(n-1-c)*M c := by
  classical
  by_cases pos : 0<n+1-3
  · apply (Nat.le_div_iff_mul_le pos).mp
    unfold prescribedAt Hypergraph.extremalNumber
    apply Finset.sup_le
    intro F hF
    simp only [Finset.mem_filter] at hF
    obtain ⟨sub,safe,count⟩ := hF
    have u : F.IsUniform 3 := fun _ h => (mem_powersetCard.mp (mem_powerset.mp sub h)).2
    apply (Nat.le_div_iff_mul_le pos).mpr
    exact markedSum F a b ab u safe c (Hypergraph.cliqueExtremalNumber n 3 4) M count
      ordinaryBound (fun K i j hij uk fk => (witnessBound K uk fk i j).trans (old i j hij _))
  · have zero : n+1-3=0 := by omega
    simp [zero]

#print axioms faceDeletionIdentity
#print axioms coedgeDeletionIdentity
#print axioms witnessBound
#print axioms ordinaryBound
#print axioms envelope
end FleetHelpers.MarkedExtremalEnvelope
