import ForestOrderStructure

namespace OrdinalRay

open Set

/-- Descending end-extension of finite subsets: every newly adjoined
letter must be strictly below every letter already present. -/
def FiniteEndExtension {A : Type} [LinearOrder A] (s t : Finset A) : Prop :=
  t ⊆ s ∧ ∀ x ∈ s, x ∉ t → ∀ y ∈ t, x < y

/-- All finite subsets of one linear order form a rooted forest under
descending end-extension. The ancestors of s are among its finitely
many subsets. -/
def finiteEndForest (A : Type) [LinearOrder A] : FiniteAncestorOrder (Finset A) where
  le := FiniteEndExtension
  lt s t := FiniteEndExtension s t ∧ ¬ FiniteEndExtension t s
  le_refl s := ⟨Finset.Subset.rfl,fun _ hx out => (out hx).elim⟩
  le_trans s t u st tu := by
    refine ⟨tu.1.trans st.1,?_⟩
    intro x hx outside y hy
    by_cases inside : x ∈ t
    · exact tu.2 x inside outside y hy
    · exact st.2 x hx inside y (tu.1 hy)
  le_antisymm _ _ st ts := Finset.Subset.antisymm ts.1 st.1
  upper_chain := by
    intro s t u st su
    by_cases incl : t ⊆ u
    · right
      exact ⟨incl,fun x hx out y hy => st.2 x (su.1 hx) out y hy⟩
    · left
      have other : u ⊆ t := by
        obtain ⟨a,ha,notu⟩ := Finset.not_subset.mp incl
        intro b hb
        by_contra nott
        exact (su.2 a (st.1 ha) notu b hb).asymm (st.2 b (su.1 hb) nott a ha)
      exact ⟨other,fun x hx out y hy => su.2 x (st.1 hx) out y hy⟩
  upper_finite := by
    intro s
    exact s.powerset.finite_toSet.subset (fun t ht => Finset.mem_powerset.mpr ht.1)

/-- Over a well-order the whole fixed forest has no infinite chain. The
least letter occurring anywhere on a putative chain belongs to a member
that admits no proper end-extension on that chain. -/
theorem finiteEndForest_no_infinite_chain (A : Type) [LinearOrder A] [WellFoundedLT A] :
    ¬ (finiteEndForest A).hasInfiniteChain := by
  classical
  rintro ⟨f,inj,chain⟩
  let U := {a : A | ∃ n : ℕ, a ∈ f n}
  have nonempty : U.Nonempty := by
    by_contra no
    have empty (n : ℕ) : f n = ∅ := Finset.eq_empty_iff_forall_notMem.mpr (fun a ha => no ⟨a,n,ha⟩)
    exact Nat.zero_ne_one (inj ((empty 0).trans (empty 1).symm))
  obtain ⟨a,⟨k,hk⟩,least⟩ := wellFounded_lt.has_min U nonempty
  have bounded (n : ℕ) : f n ⊆ f k := by
    have comp : FiniteEndExtension (f n) (f k) ∨ FiniteEndExtension (f k) (f n) := by
      rcases lt_trichotomy n k with lt | eq | gt
      · exact chain n k lt
      · subst n
        exact Or.inl ((finiteEndForest A).le_refl _)
      · exact (chain k n gt).symm
    rcases comp with more | less
    · intro b hb
      by_contra out
      exact least b ⟨n,hb⟩ (more.2 b hb out a hk)
    · exact less.1
  apply Set.infinite_range_of_injective inj
  apply (f k).powerset.finite_toSet.subset
  rintro s ⟨n,rfl⟩
  exact Finset.mem_powerset.mpr (bounded n)

end OrdinalRay

#print axioms OrdinalRay.finiteEndForest
#print axioms OrdinalRay.finiteEndForest_no_infinite_chain
