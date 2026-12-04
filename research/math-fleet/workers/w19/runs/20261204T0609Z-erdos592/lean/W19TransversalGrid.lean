/- SPDX-License-Identifier: Apache-2.0 -/
import W19UniformRanks

/-! A countable family of principal-order blocks. Each block lies in one
neighborhood. Small common-neighbor sections suffice to select one point
from every block, all pairwise independent. -/
namespace W19TransversalGrid
open Ordinal Set
universe u v

theorem select {X V : Type u} {I : Type v} [LinearOrder X] [WellFoundedLT X]
    [LinearOrder V] [WellFoundedLT V] [Countable I] [Nonempty I]
    {a : Ordinal.{u}} (hX : typeLT X = ω^a) (g : SimpleGraph V)
    (p : I → X → V) (inc : ∀ i, StrictMono (p i)) (center : I → V)
    (linked : ∀ i x, g.Adj (center i) (p i x))
    (small : ∀ i j x, typeLT (g.commonNeighbors (center i) (p j x)) < ω^a) :
    ∃ f : I → X, ∀ i j, ¬g.Adj (p i (f i)) (p j (f j)) := by
  classical
  let := Encodable.ofCountable I
  let index (n : ℕ) := (Encodable.decode (α := I) n).getD (Classical.choice ‹Nonempty I›)
  have dec (i : I) : index (Encodable.encode i) = i := by simp [index]
  have : Nonempty X := (type_ne_zero_iff_nonempty (r := LT.lt)).mp
    (by rw [hX]; exact opow_ne_zero _ omega0_ne_zero)
  have next (n : ℕ) (old : ∀ k : ℕ, k < n → X) :
      ∃ x : X, ∀ k (h : k < n), ¬g.Adj (p (index k) (old k h)) (p (index n) x) := by
    let cuts (i : Fin n) := g.commonNeighbors (center (index n)) (p (index i.val) (old i.val i.isLt))
    obtain ⟨f,_,avoid⟩ := W19UniformRanks.avoidFinite (p (index n)) (inc _) hX cuts
      (fun i => small _ _ _) Finset.univ
    let x := f (Classical.choice ‹Nonempty X›)
    refine ⟨x,fun k h adj => ?_⟩
    exact avoid _ ⟨k,h⟩ (Finset.mem_univ _) (g.mem_commonNeighbors.mpr ⟨linked _ _,adj⟩)
  choose pick good using next
  let x : ℕ → X := Nat.lt_wfRel.wf.fix pick
  have separated {i j : ℕ} (h : i < j) : ¬g.Adj (p (index i) (x i)) (p (index j) (x j)) := by
    have e : x j = pick j (fun k _ => x k) := WellFounded.fix_eq _ _ j
    rw [e]
    exact good j (fun k _ => x k) i h
  refine ⟨fun i => x (Encodable.encode i),fun i j => ?_⟩
  have all (r s : ℕ) : ¬g.Adj (p (index r) (x r)) (p (index s) (x s)) := by
    rcases lt_trichotomy r s with h|rfl|h
    · exact separated h
    · exact g.loopless.irrefl _
    · exact fun adj => separated h adj.symm
  simpa only [dec] using all (Encodable.encode i) (Encodable.encode j)
end W19TransversalGrid
