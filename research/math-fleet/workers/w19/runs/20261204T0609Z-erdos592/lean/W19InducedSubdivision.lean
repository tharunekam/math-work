/- SPDX-License-Identifier: Apache-2.0 -/
import W19SubdivisionRows

/-! Exact adjacency on all vertices of the protected extension sequence.
This yields a graph embedding and therefore an induced subdivision. -/
namespace W19InducedSubdivision
open Ordinal Set W19OmegaRows W19ProtectedFans W19SubdivisionRows W19CliqueSubdivision
open scoped SimpleGraph
variable {g : SimpleGraph Carrier} {q : Base g} (s : Sequence q)

private abbrev B (j : ℕ) := (s.row j).branch.val
private abbrev Pos := Σ j : ℕ, Fin j
private abbrev M (p : Pos) := (s.row p.1).mid p.2
private abbrev old (n : ℕ) : Past q n := fun i _ => s.row i

private theorem oldB {i j : ℕ} (h : i < j) : B s i ∈ seen (old s j) :=
  branch_seen _ ⟨i,h⟩

private theorem oldM {p : Pos} {j : ℕ} (h : p.1 < j) : M s p ∈ seen (old s j) :=
  mid_seen _ ⟨p.1,h⟩ p.2

private theorem branch_inc : StrictMono (B s) :=
  fun _ j h => ((s.valid j).fresh _ (oldB s h)).1

private theorem branch_nonadj (i j : ℕ) : ¬g.Adj (B s i) (B s j) := by
  rcases lt_trichotomy i j with h|rfl|h
  · exact ((s.valid j).fresh _ (oldB s h)).2
  · exact g.loopless.irrefl _
  · exact fun adj => ((s.valid i).fresh _ (oldB s h)).2 adj.symm

private theorem branch_mid_distinct (p : Pos) (k : ℕ) : M s p ≠ B s k := by
  rcases lt_trichotomy k p.1 with h|rfl|h
  · intro eq
    apply ((s.valid p.1).inserted p.2).2.1
    change M s p ∈ seen (old s p.1)
    rw [eq]
    exact oldB s h
  · exact ((s.valid p.1).inserted p.2).2.2.2.1.ne
  · exact ((s.valid k).fresh _ (oldM s h)).1.ne

private theorem mid_injective : Function.Injective (M s) := by
  rintro ⟨j,i⟩ ⟨k,h⟩ eq
  rcases lt_trichotomy j k with lt|rfl|lt
  · exfalso
    apply ((s.valid k).inserted h).2.1
    change M s ⟨k,h⟩ ∈ seen (old s k)
    rw [← eq]
    exact oldM s (p := ⟨j,i⟩) lt
  · have br := (s.valid j).split i h eq
    have idx : i.val = h.val := (branch_inc s).injective (congrArg Subtype.val br)
    exact congrArg (Sigma.mk j) (Fin.ext idx)
  · exfalso
    apply ((s.valid j).inserted i).2.1
    change M s ⟨j,i⟩ ∈ seen (old s j)
    rw [eq]
    exact oldM s (p := ⟨k,h⟩) lt

private theorem branch_mid_edge (k : ℕ) (p : Pos) :
    g.Adj (B s k) (M s p) ↔ k = p.2.val ∨ k = p.1 := by
  have ch := (s.valid p.1).inserted p.2
  constructor
  · intro adj
    rcases lt_trichotomy k p.1 with lt|eq|gt
    · left
      by_contra ne
      exact ch.2.2.2.2 _ (oldB s lt) (fun h => ne ((branch_inc s).injective h)) adj
    · exact Or.inr eq
    · exact False.elim (((s.valid k).fresh _ (oldM s gt)).2 adj.symm)
  · rintro (rfl|rfl)
    · exact ch.2.2.1
    · exact ch.2.2.2.1.symm

private theorem mid_nonadj (a b : Pos) : ¬g.Adj (M s a) (M s b) := by
  have earlier (p t : Pos) (h : p.1 < t.1) : ¬g.Adj (M s p) (M s t) :=
    ((s.valid t.1).inserted t.2).2.2.2.2 _ (oldM s h) (branch_mid_distinct s p _)
  obtain ⟨j,i⟩ := a
  obtain ⟨k,h⟩ := b
  rcases lt_trichotomy j k with lt|rfl|gt
  · exact earlier _ _ lt
  · exact (s.valid j).separate i h
  · exact fun adj => earlier _ _ gt adj.symm

private def pos (e : Edge) : Pos := ⟨right e,⟨e.1, by unfold right; omega⟩⟩

private theorem pos_inj : Function.Injective pos := by
  rintro ⟨i,d⟩ ⟨j,e⟩ eq
  have l := congrArg (fun p : Pos => p.2.val) eq
  have r := congrArg Sigma.fst eq
  change i = j at l
  change i+d+1 = j+e+1 at r
  subst j
  congr 1
  omega

include s in
theorem embedding : ∃ c : subdivision ↪g g, Set.range c ⊆ q.space ∧
    StrictMono (fun i : ℕ => c (.inl i)) := by
  let f : Sum ℕ Edge → Carrier := Sum.elim (B s) (fun e => M s (pos e))
  have inj : Function.Injective f := by
    intro p t eq
    cases p with
    | inl i =>
      cases t with
      | inl j => exact congrArg Sum.inl ((branch_inc s).injective eq)
      | inr e => exact (branch_mid_distinct s (pos e) i eq.symm).elim
    | inr e =>
      cases t with
      | inl i => exact (branch_mid_distinct s (pos e) i eq).elim
      | inr k => exact congrArg Sum.inr (pos_inj (mid_injective s eq))
  have edges (p t) : g.Adj (f p) (f t) ↔ subdivision.Adj p t := by
    cases p with
    | inl i =>
      cases t with
      | inl j => exact iff_of_false (branch_nonadj s i j) id
      | inr e => exact branch_mid_edge s i (pos e)
    | inr e =>
      cases t with
      | inl i => exact (g.adj_comm _ _).trans (branch_mid_edge s i (pos e))
      | inr k => exact iff_of_false (mid_nonadj s (pos e) (pos k)) id
  let c : subdivision ↪g g := ⟨⟨f,inj⟩,edges _ _⟩
  refine ⟨c,?_,branch_inc s⟩
  rintro x ⟨p,rfl⟩
  cases p with
  | inl i => exact q.inside (s.row i).branch.property
  | inr e => exact ((s.valid (pos e).1).inserted (pos e).2).1

theorem inside (g : SimpleGraph Carrier) (tri : g.CliqueFree 3) (finite : FiniteCodegrees g)
    (noFull : ∀ I : Set Carrier, g.IsIndepSet I → typeLT I ≠ target)
    (S : Set Carrier) (hS : typeLT S = target) :
    ∃ c : subdivision ↪g g, Set.range c ⊆ S ∧ StrictMono (fun i : ℕ => c (.inl i)) := by
  obtain ⟨q,hq⟩ := from_countergraph g tri noFull S hS
  obtain ⟨s⟩ := construct tri finite q
  obtain ⟨c,hc,inc⟩ := embedding s
  exact ⟨c,hc.trans hq,inc⟩

end W19InducedSubdivision
