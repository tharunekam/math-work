import SparseNaturalRank
import HereditaryPruningSpectrum

/-! Natural ranks and countable partitions of a carrier missing a principal independent order type. -/

namespace OrdinalRay

open Cardinal Ordinal Set SimpleGraph DegreePruning
open scoped Cardinal

variable {V : Type} [LinearOrder V] [WellFoundedLT V]

/-- In a rayless graph with sparse natural ranks, a bounded-rank sublevel
already supplies every eligible principal independent order type fitting in it. -/
theorem principal_copy_in_bounded_rank {κ : Cardinal} (reg : κ.IsRegular)
    (G : SimpleGraph V) (noRay : ¬ HasRay G) (f : V → ℕ) (sparse : SparseUpward κ G.neighborSet f)
    (η : Ordinal) (eligible : κ ≤ (ω ^ η).card) (n : ℕ)
    (fits : ω ^ η ≤ typeLT {v : V // f v ≤ n}) : ω ^ η ∈ independentSpectrum G := by
  classical
  let S := {v : V | f v ≤ n}
  let incl : S → V := Subtype.val
  let H := G.comap incl
  let g (v : S) := f (incl v)
  have faithful : Function.Injective incl := Subtype.val_injective
  have increasing : StrictMono incl := fun _ _ h => h
  have sublevelSparse : SparseUpward κ H.neighborSet g := by
    intro v
    let liftPoint : ↥(H.neighborSet v ∩ {w : S | g v ≤ g w}) →
        ↥(G.neighborSet (incl v) ∩ {w : V | f (incl v) ≤ f w}) :=
      fun w => ⟨incl w.val,w.property.1,w.property.2⟩
    have inj : Function.Injective liftPoint := by
      intro x y eq
      apply Subtype.ext
      apply faithful
      exact congrArg Subtype.val eq
    exact (Cardinal.mk_le_of_injective inj).trans_lt (sparse (incl v))
  have empty : layer κ H.neighborSet Set.univ ((n+1 : ℕ) : Ordinal) = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro v hv
    have bound := wins_le_sparse_rank sublevelSparse (n+1) v ((wins_iff_layer κ H.neighborSet (n+1) v).mpr hv)
    exact (Nat.not_succ_le_self n) (bound.trans v.property)
  have inside := principal_suborders_of_finite_pruning H (rayless_comap G noRay incl faithful)
    η reg eligible fits (n+1) empty
  exact spectrum_comap_subset G incl increasing inside

/-- Every counterexample at a principal type obeys a dichotomy. Either it is
the union of increasing rank sublevels of smaller order type with locally small
upward degree, or one vertex has cofinally late finite horizon fibers of size κ. -/
theorem missing_principal_rank_dichotomy {κ : Cardinal} (reg : κ.IsRegular)
    (unc : ℵ₀ < κ) (G : SimpleGraph V) (noRay : ¬ HasRay G) (η : Ordinal)
    (eligible : κ ≤ (ω ^ η).card) (missing : ω ^ η ∉ independentSpectrum G) :
    (∃ f : V → ℕ, SparseUpward κ G.neighborSet f ∧
      ∀ n, typeLT {v : V // f v ≤ n} < ω ^ η) ∨
    (∃ v, (∀ n : ℕ, wins κ G.neighborSet n v) ∧
      #(G.neighborSet v ∩ {w | ∀ n : ℕ, wins κ G.neighborSet n w} : Set V) < ℵ₀ ∧
      ∀ n : ℕ, ∃ m, n ≤ m ∧ κ ≤ #(exactHorizonNeighbors κ G.neighborSet v m)) := by
  classical
  by_cases rank : ∃ f : V → ℕ, SparseUpward κ G.neighborSet f
  · obtain ⟨f,sparse⟩ := rank
    exact Or.inl ⟨f,sparse,fun n => lt_of_not_ge (fun fits =>
      missing (principal_copy_in_bounded_rank reg G noRay f sparse η eligible n fits))⟩
  · have cf : ℵ₀ < κ.ord.cof := by simpa only [reg.cof_ord] using unc
    exact Or.inr ((no_sparse_rank_iff_large_horizon_vertex cf G noRay).mp rank)

end OrdinalRay

#print axioms OrdinalRay.principal_copy_in_bounded_rank
#print axioms OrdinalRay.missing_principal_rank_dichotomy
