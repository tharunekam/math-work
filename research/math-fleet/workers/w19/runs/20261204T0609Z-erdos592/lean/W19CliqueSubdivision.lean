/- SPDX-License-Identifier: Apache-2.0 -/
import W19BranchSequence
import Mathlib.Data.Nat.Pairing
import Mathlib.Combinatorics.SimpleGraph.Copy

/-! A triangle-free graph on the first transfinite one-summand ordinal has
a full independent subset or contains the once-subdivided countably infinite
complete graph. The second alternative is ordinary subgraph containment. -/
namespace W19CliqueSubdivision
open Ordinal Set W19OmegaRows W19CodegreeFans
open scoped SimpleGraph

abbrev Edge := ℕ × ℕ
def right (e : Edge) := e.1 + e.2 + 1

/-- An edge position (i,d) represents exactly the edge from i to i+d+1. -/
theorem edge_positions (i j : ℕ) (h : i < j) : ∃! e : Edge, e.1 = i ∧ right e = j := by
  refine ⟨(i,j-(i+1)),⟨rfl,?_⟩,?_⟩
  · simp only [right]
    omega
  · rintro ⟨a,b⟩ ⟨rfl,he⟩
    simp only [right] at he
    congr 1
    omega

def incidence : Sum ℕ Edge → Sum ℕ Edge → Prop
  | .inl i, .inr e | .inr e, .inl i => i = e.1 ∨ i = right e
  | _, _ => False

/-- The two parts are original branch vertices and distinct edge midpoints. -/
def subdivision : SimpleGraph (Sum ℕ Edge) where
  Adj := incidence
  symm := ⟨by intro u v eq; cases u <;> cases v <;> exact eq⟩
  loopless := ⟨by intro x; cases x <;> exact id⟩

theorem contained (g : SimpleGraph Carrier) (tri : g.CliqueFree 3)
    (S : Set Carrier) (hS : typeLT S = target)
    (noFull : ∀ I ⊆ S, g.IsIndepSet I → typeLT I ≠ target) :
    ∃ c : subdivision.Copy g, Set.range c ⊆ S ∧
      StrictMono (fun i : ℕ => c (.inl i)) ∧
      ∀ i j : ℕ, ¬g.Adj (c (.inl i)) (c (.inl j)) := by
  classical
  let budget (i j : ℕ) := Nat.pair i (j-(i+1))
  obtain ⟨b,hm,hb,ind,large⟩ := W19BranchSequence.branches g tri S hS noFull budget
  let A (k : ℕ) := Common g S (b (Nat.unpair k).1) (b (right (Nat.unpair k)))
  have enough (k : ℕ) : Nonempty (Fin (k+1) ↪ A k) := by
    let e := Nat.unpair k
    have lt : e.1 < right e := by unfold right; omega
    have shape : right e - (e.1+1) = e.2 := by unfold right; omega
    have eq : budget e.1 (right e) = k := by
      change Nat.pair e.1 (right e - (e.1+1)) = k
      rw [shape]
      exact Nat.pair_unpair k
    simpa only [eq] using large e.1 (right e) lt
  obtain ⟨rep,hr⟩ := W19BranchSequence.representatives A enough
  let mid (e : Edge) := rep (Nat.pair e.1 e.2)
  have info (e : Edge) : mid e ∈ Common g S (b e.1) (b (right e)) := by
    simpa only [A,mid,Nat.unpair_pair,Prod.mk.eta] using hr (Nat.pair e.1 e.2)
  have mi : Function.Injective mid := by
    intro p q eq
    have same := congrArg Nat.unpair (rep.injective eq)
    simpa only [Nat.unpair_pair,Prod.mk.eta] using same
  have apart (i : ℕ) (e : Edge) : b i ≠ mid e := by
    intro eq
    have adj : g.Adj (b e.1) (mid e) := (info e).2.1
    exact ind e.1 i (eq ▸ adj)
  let f : Sum ℕ Edge → Carrier := Sum.elim b mid
  have inj : Function.Injective f := by
    intro p q eq
    cases p with
    | inl i =>
      cases q with
      | inl j => exact congrArg Sum.inl (hm.injective eq)
      | inr e => exact (apart i e eq).elim
    | inr e =>
      cases q with
      | inl i => exact (apart i e eq.symm).elim
      | inr a => exact congrArg Sum.inr (mi eq)
  have map {p q} (adj : subdivision.Adj p q) : g.Adj (f p) (f q) := by
    cases p with
    | inl i =>
      cases q with
      | inl j => exact False.elim adj
      | inr e =>
        rcases adj with rfl | rfl
        · exact (info e).2.1
        · exact (info e).2.2.symm
    | inr e =>
      cases q with
      | inl i =>
        rcases adj with rfl | rfl
        · exact (info e).2.1.symm
        · exact (info e).2.2
      | inr d => exact False.elim adj
  let c : subdivision.Copy g := ⟨⟨f,map⟩,inj⟩
  refine ⟨c,?_,hm,ind⟩
  rintro x ⟨i,rfl⟩
  cases i with
  | inl j => exact hb j
  | inr e => exact (info e).1

/-- The canonical ordinal version works on any well-order containing a copy
of the target. It uses Mathlib's ordinary graph-containment predicate. -/
theorem independent_of_excluded_subdivision {V : Type} [LinearOrder V] [WellFoundedLT V]
    (room : target ≤ typeLT V) (g : SimpleGraph V) (tri : g.CliqueFree 3)
    (exclude : ¬ subdivision ⊑ g) :
    ∃ I : Set V, g.IsIndepSet I ∧ typeLT I = target := by
  obtain ⟨f⟩ := type_le_iff'.mp (carrier_type.le.trans room)
  let e : Carrier ↪o V := OrderEmbedding.ofStrictMono f (fun _ _ h => f.map_rel_iff.mpr h)
  let embed := SimpleGraph.Embedding.comap e.toEmbedding g
  by_contra! no
  have noPull (J : Set Carrier) (_ : J ⊆ Set.univ) (hJ : (g.comap e).IsIndepSet J) :
      typeLT J ≠ target := by
    obtain ⟨hi,ht⟩ := W19OrdinalCoreNarrow.independent_image_of_comap e g hJ
    exact fun eq => no _ hi (ht.trans eq)
  have hU : typeLT (Set.univ : Set Carrier) = target :=
    (OrderIso.Set.univ (α := Carrier)).ordinalType_congr.trans carrier_type
  obtain ⟨c,_,_,_⟩ := contained (g.comap e) (tri.comap embed.isContained) _ hU noPull
  exact exclude ⟨embed.toCopy.comp c⟩

end W19CliqueSubdivision
