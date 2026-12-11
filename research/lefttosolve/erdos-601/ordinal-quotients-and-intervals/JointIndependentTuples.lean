import InfiniteCodegreeClosure
import HomogeneousPairs

namespace OrdinalRay

open SimpleGraph Set

/-- The ordered half-graph pattern with no diagonal edges forces a ray. The two shores may overlap. -/
theorem hasRay_of_ordered_half_graph {V : Type} (G : SimpleGraph V) (a b : ℕ → V)
    (diag : ∀ i, ¬ G.Adj (a i) (b i)) (edges : ∀ i j, i < j → G.Adj (a i) (b j)) :
    HasRay G := by
  have adiff (i j : ℕ) (h : i < j) : a i ≠ a j := by
    intro eq
    exact diag j (eq ▸ edges i j h)
  have bdiff (i j : ℕ) (h : i < j) : b i ≠ b j := by
    intro eq
    exact diag i (eq.symm ▸ edges i j h)
  have ai : Function.Injective a := by
    intro i j eq
    rcases lt_trichotomy i j with h|h|h
    · exact (adiff i j h eq).elim
    · exact h
    · exact (adiff j i h eq.symm).elim
  have bi : Function.Injective b := by
    intro i j eq
    rcases lt_trichotomy i j with h|h|h
    · exact (bdiff i j h eq).elim
    · exact h
    · exact (bdiff j i h eq.symm).elim
  apply (hasRay_infiniteCodegreeClosure_iff G).mp
  refine ⟨a,ai,fun i => ?_⟩
  apply infiniteCodegreeClosure_closed G _ _ (adiff _ _ (Nat.lt_succ_self _))
  let tail (n : ℕ) := b (i+2+n)
  have injective : Function.Injective tail := fun _ _ eq => Nat.add_left_cancel (bi eq)
  intro small
  apply Set.infinite_range_of_injective injective
  apply small.subset
  rintro _ ⟨n,rfl⟩
  exact ⟨le_infiniteCodegreeClosure G (edges i (i+2+n) (by omega)),
    le_infiniteCodegreeClosure G (edges (i+1) (i+2+n) (by omega))⟩

/-- In any sequence of independent tuples of one fixed finite shape, infinitely
many tuples together form an independent set. Repetitions within tuples are allowed. -/
theorem infinite_jointly_independent_tuples {V I : Type} [Finite I] (G : SimpleGraph V)
    (rayless : ¬ HasRay G) (p : ℕ → I → V) (indep : ∀ i a b, ¬ G.Adj (p i a) (p i b)) :
    ∃ f : ℕ → ℕ, Function.Injective f ∧ ∀ i j a b, ¬ G.Adj (p (f i) a) (p (f j) b) := by
  classical
  let color (i j : ℕ) (a b : I) : Bool := decide (G.Adj (p i a) (p j b))
  obtain ⟨f,c,injective,same⟩ := homogeneous_pairs color
  have clear (a b : I) : c a b = false := by
    by_contra bad
    have all (i j : ℕ) (ij : i < j) : G.Adj (p (f i) a) (p (f j) b) := by
      have h := congrFun (congrFun (same i j ij) a) b
      have t : c a b = true := by cases h' : c a b <;> simp_all
      exact of_decide_eq_true (h.trans t)
    exact rayless (hasRay_of_ordered_half_graph G (fun i => p (f i) a) (fun i => p (f i) b)
      (fun i => indep _ a b) all)
  have forward (i j : ℕ) (ij : i < j) (a b : I) : ¬ G.Adj (p (f i) a) (p (f j) b) := by
    have h := congrFun (congrFun (same i j ij) a) b
    exact of_decide_eq_false (h.trans (clear a b))
  refine ⟨f,injective,?_⟩
  intro i j a b
  rcases lt_trichotomy i j with h|rfl|h
  · exact forward _ _ h a b
  · exact indep _ a b
  · exact fun e => forward _ _ h b a e.symm

/-- A pairwise incompatible family of independent tuples of fixed finite shape is finite. -/
theorem finite_incompatible_independent_tuples {V I J : Type} [Finite I] (G : SimpleGraph V)
    (rayless : ¬ HasRay G) (p : J → I → V) (indep : ∀ i a b, ¬ G.Adj (p i a) (p i b))
    (conflict : ∀ i j, i ≠ j → ∃ a b, G.Adj (p i a) (p j b)) : Finite J := by
  classical
  by_contra nonfinite
  have : Infinite J := not_finite_iff_infinite.mp nonfinite
  let e := Infinite.natEmbedding J
  obtain ⟨f,inj,no⟩ := infinite_jointly_independent_tuples G rayless
    (fun i => p (e i)) (fun i => indep (e i))
  obtain ⟨a,b,h⟩ := conflict (e (f 0)) (e (f 1)) (fun eq => Nat.zero_ne_one (inj (e.injective eq)))
  exact no 0 1 a b h

end OrdinalRay

#print axioms OrdinalRay.hasRay_of_ordered_half_graph
#print axioms OrdinalRay.infinite_jointly_independent_tuples
#print axioms OrdinalRay.finite_incompatible_independent_tuples
