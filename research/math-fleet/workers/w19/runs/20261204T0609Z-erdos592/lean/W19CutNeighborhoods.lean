/- SPDX-License-Identifier: Apache-2.0
A full-order counterexample forces a single ordinal cut with infinitely
many distinct neighborhoods on its far side. The cut witness has both a
monotone sequence of rows and a monotone sequence distinguishing them.
-/
import W19SeparatedOrdinalLadder
namespace W19CutNeighborhoods
open Ordinal Set W19InducedHalfGraph W19SeparatedOrdinalLadder
universe u
variable {V : Type u} [LinearOrder V]

def traces (G : SimpleGraph V) (c : V) : Set (Set V) :=
  {T | ∃ x<c,T=G.neighborSet x ∩ Ici c}

theorem cut (G : SimpleGraph V) (e : ladder ↪g G) (ordered : Ordered e) :
    ∃ c : V,(traces G c).Infinite := by
  obtain ⟨ml,mr,sep⟩ := ordered
  let l (i : ℕ) := e (.inl i)
  let r (i : ℕ) := e (.inr i)
  have edge (i j : ℕ) : G.Adj (l i) (r j) ↔ i≤j := e.map_rel_iff
  have many (p : ℕ→V) (c : V) (before : ∀ i,p i<c)
      (dist : ∀ i j : ℕ,i<j → ∃ y,c≤y ∧ ¬(G.Adj (p i) y ↔ G.Adj (p j) y)) :
      (traces G c).Infinite := by
    let f (i : ℕ) : Set V := G.neighborSet (p i) ∩ Ici c
    have different (i j : ℕ) (lt : i<j) : f i ≠ f j := by
      obtain ⟨y,hi,ne⟩ := dist i j lt
      intro eq
      apply ne
      have test := Set.ext_iff.mp eq y
      simpa only [f,mem_inter_iff,SimpleGraph.mem_neighborSet,mem_Ici,hi,and_true] using test
    have inj : Function.Injective f := by
      intro i j eq
      rcases lt_trichotomy i j with lt|same|gt
      · exact (different i j lt eq).elim
      · exact same
      · exact (different j i gt eq.symm).elim
    apply (infinite_range_of_injective inj).mono
    rintro _ ⟨i,rfl⟩
    exact ⟨p i,before i,rfl⟩
  rcases sep with lr|rl
  · refine ⟨r 0,many l (r 0) (fun i=>lr i 0) ?_⟩
    intro i j lt
    exact ⟨r i,mr.monotone (Nat.zero_le i),fun eq=>lt.not_ge ((edge j i).mp (eq.mp ((edge i i).mpr le_rfl)))⟩
  · refine ⟨l 0,many r (l 0) (fun i=>rl 0 i) ?_⟩
    intro i j lt
    exact ⟨l j,ml.monotone (Nat.zero_le j),fun eq=>lt.not_ge ((edge j i).mp ((eq.mpr ((edge j j).mpr le_rfl).symm).symm))⟩

theorem finite_cuts (δ : Ordinal.{0}) (hc : δ.card≤Cardinal.aleph0)
    (G : SimpleGraph (ω^δ).ToType) (free : G.CliqueFree 3)
    (finite : ∀ c,(traces G c).Finite) :
    ∃ I : Set (ω^δ).ToType,G.IsIndepSet I ∧ typeLT I=ω^δ := by
  by_contra bad
  obtain ⟨e,ordered⟩ := W19SeparatedOrdinalLadder.ordinal δ hc G free bad
  obtain ⟨c,inf⟩ := cut G e ordered
  exact inf (finite c)
end W19CutNeighborhoods
