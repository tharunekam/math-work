import Ray
import Mathlib.SetTheory.Cardinal.Regular
import Mathlib.Combinatorics.SimpleGraph.Clique

/-! The regular-cardinal Erdős–Dushnik–Miller argument on arbitrary vertex types. -/

namespace OrdinalRay

open Cardinal Ordinal SimpleGraph
open scoped Cardinal

universe u

/-- If a positive set always has a vertex with a positive neighborhood inside
it, iterating the neighborhoods constructs an infinite clique. -/
theorem clique_from_large_neighborhoods {V : Type u} (G : SimpleGraph V)
    (large : Set V → Prop) (start : large Set.univ)
    (extend : ∀ S, large S → ∃ x ∈ S, large (S ∩ G.neighborSet x)) :
    ∃ f : ℕ → V, Function.Injective f ∧ ∀ i j, i < j → G.Adj (f i) (f j) := by
  classical
  let St := {S : Set V // large S}
  let pick (s : St) := (extend s.val s.property).choose
  have spec (s : St) : pick s ∈ s.val ∧ large (s.val ∩ G.neighborSet (pick s)) :=
    (extend s.val s.property).choose_spec
  let next (s : St) : St := ⟨s.val ∩ G.neighborSet (pick s), (spec s).2⟩
  let seq : ℕ → St := Nat.rec ⟨Set.univ, start⟩ (fun _ s => next s)
  let f (n : ℕ) := pick (seq n)
  have anti : Antitone (fun n => (seq n).val) := antitone_nat_of_succ_le (fun _ _ h => h.1)
  have edge (i j : ℕ) (ij : i < j) : G.Adj (f i) (f j) := by
    have h : f j ∈ (seq (i+1)).val := anti (Nat.succ_le_of_lt ij) (spec (seq j)).1
    exact h.2
  refine ⟨f, ?_, edge⟩
  intro i j eq
  rcases lt_trichotomy i j with lt | same | gt
  · have h := edge i j lt
    rw [eq] at h
    exact (G.loopless.irrefl _ h).elim
  · exact same
  · have h := edge j i gt
    rw [eq] at h
    exact (G.loopless.irrefl _ h).elim

/-- In a graph with no infinite clique, some subset of the prescribed infinite
size has all its relative neighborhoods strictly below that size. -/
theorem sparse_large_set {V : Type u} (G : SimpleGraph V) (c : Cardinal.{u}) (size : c ≤ #V)
    (no_clique : ¬ ∃ f : ℕ → V, Function.Injective f ∧ ∀ i j, i < j → G.Adj (f i) (f j)) :
    ∃ A : Set V, c ≤ #A ∧ ∀ x ∈ A, #(A ∩ G.neighborSet x : Set V) < c := by
  classical
  by_contra none
  apply no_clique
  apply clique_from_large_neighborhoods G (fun S => c ≤ #S) (by simpa using size)
  intro A large
  by_contra dead
  apply none
  refine ⟨A, large, ?_⟩
  intro x hx
  by_contra! heavy
  exact dead ⟨x, hx, heavy⟩

/-- A regular cardinal of vertices in a graph without an infinite clique
supports an independent injection indexed by the full initial ordinal. -/
theorem regular_independent_or_clique {V : Type u} (G : SimpleGraph V)
    (c : Cardinal.{u}) (hc : c.IsRegular) (size : c ≤ #V)
    (no_clique : ¬ ∃ f : ℕ → V, Function.Injective f ∧ ∀ i j, i < j → G.Adj (f i) (f j)) :
    ∃ f : c.ord.ToType → V, Function.Injective f ∧ ∀ i j, i < j → ¬ G.Adj (f i) (f j) := by
  classical
  obtain ⟨A, large, thin⟩ := sparse_large_set G c size no_clique
  let blocked (x : A) : Set V := insert x.val (A ∩ G.neighborSet x.val)
  have small (x : A) : #(blocked x) < c := by
    apply Cardinal.mk_insert_le.trans_lt
    rw [add_comm]
    exact Cardinal.one_add_lt_of_lt hc.aleph0_le (thin x.val x.property)
  let I := c.ord.ToType
  have chooseNext (i : I) (prev : ∀ j : I, j < i → A) :
      ∃ y : A, ∀ j hj, y.val ∉ blocked (prev j hj) := by
    let U : Set V := ⋃ j : Set.Iio i, blocked (prev j.val j.property)
    have short : #(Set.Iio i : Set I) < c := by
      have h := Cardinal.mk_Iio_lt i (by change (#c.ord.ToType).ord = typeLT c.ord.ToType; simp)
      simpa only [I, Cardinal.mk_toType, Cardinal.card_ord] using h
    have bound : #U < c :=
      (Cardinal.card_iUnion_lt_iff_forall_of_isRegular hc short).2 (fun j => small _)
    by_contra none
    have sub : A ⊆ U := by
      intro x hx
      by_contra outside
      apply none
      refine ⟨⟨x,hx⟩, ?_⟩
      intro j hj mem
      exact outside (Set.mem_iUnion.mpr ⟨⟨j,hj⟩,mem⟩)
    exact bound.not_ge (large.trans (Cardinal.mk_subtype_le_of_subset sub))
  let pick (i : I) (prev : ∀ j : I, j < i → A) := (chooseNext i prev).choose
  let seq : I → A := wellFounded_lt.fix pick
  have eqn (i : I) : seq i = pick i (fun j _ => seq j) := WellFounded.fix_eq _ _ _
  have avoids (i : I) : ∀ j, j < i → (seq i).val ∉ blocked (seq j) := by
    let P (x : A) := ∀ j, j < i → x.val ∉ blocked (seq j)
    change P (seq i)
    exact (congrArg P (eqn i)).mpr (chooseNext i (fun j _ => seq j)).choose_spec
  have ne (i j : I) (lt : i < j) : (seq i).val ≠ (seq j).val := by
    intro eq
    apply avoids j i lt
    exact Set.mem_insert_iff.mpr (Or.inl eq.symm)
  refine ⟨fun i => (seq i).val, ?_, ?_⟩
  · intro i j eq
    rcases lt_trichotomy i j with lt | same | gt
    · exact (ne i j lt eq).elim
    · exact same
    · exact (ne j i gt eq.symm).elim
  · intro i j lt edge
    exact avoids j i lt (Set.mem_insert_iff.mpr (Or.inr ⟨(seq j).property, edge⟩))

end OrdinalRay

#print axioms OrdinalRay.clique_from_large_neighborhoods
#print axioms OrdinalRay.sparse_large_set
#print axioms OrdinalRay.regular_independent_or_clique
