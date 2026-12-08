import FiniteHorizonMultiplicity
import FirstLimitPathGame

/-! Natural-number ranks characterize exhaustion at the first limit pruning stage. -/

namespace DegreePruning

open Cardinal Ordinal Set SimpleGraph
open scoped Cardinal

variable {V : Type}

/-- Only the neighbors of equal or greater rank count toward this degree bound. -/
def SparseUpward (κ : Cardinal) (N : V → Set V) (f : V → ℕ) : Prop :=
  ∀ v, #(N v ∩ {w | f v ≤ f w} : Set V) < κ

/-- Any natural-valued upward-sparse rank bounds the number of moves the walker can force. -/
theorem wins_le_sparse_rank {κ : Cardinal} {N : V → Set V} {f : V → ℕ}
    (sparse : SparseUpward κ N f) (n : ℕ) (v : V) (play : wins κ N n v) : n ≤ f v := by
  induction n generalizing v with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    by_contra! short
    obtain ⟨w,edge,outside,tail⟩ := play (N v ∩ {w | f v ≤ f w}) (sparse v)
    exact outside ⟨edge,(show f v ≤ n by omega).trans (ih w tail)⟩

/-- The least losing horizon supplies a simultaneous rank on the whole graph. -/
theorem sparse_rank_of_vertexwise_loss {κ : Cardinal} {N : V → Set V}
    (loss : ∀ v, ∃ n, ¬ wins κ N n v) : ∃ f : V → ℕ, SparseUpward κ N f := by
  classical
  let f (v : V) := Nat.find (loss v)
  refine ⟨f,?_⟩
  intro v
  have stop : ¬ wins κ N (f v) v := Nat.find_spec (loss v)
  have positive : f v ≠ 0 := by
    intro eq
    rw [eq] at stop
    exact stop True.intro
  obtain ⟨n,e⟩ := Nat.exists_eq_succ_of_ne_zero positive
  rw [e] at stop
  apply lt_of_not_ge
  intro big
  apply stop
  intro B few
  obtain ⟨w,⟨edge,rank⟩,outside⟩ := (large_iff_escapes _).mp big B few
  refine ⟨w,edge,outside,?_⟩
  by_contra lost
  have ranked : f v ≤ f w := rank
  have earlier : n < f w := by omega
  exact (Nat.find_min (loss w) earlier) lost

/-- For arbitrary neighborhoods and thresholds, disappearance at ω is exactly
the existence of a natural-valued rank with small upward neighborhoods. -/
theorem empty_omega_iff_sparse_rank (κ : Cardinal) (N : V → Set V) :
    layer κ N Set.univ ω = ∅ ↔ ∃ f : V → ℕ, SparseUpward κ N f := by
  classical
  constructor
  · intro empty
    apply sparse_rank_of_vertexwise_loss
    intro v
    by_contra! survives
    have mem := (omega_layer_iff_all_finite_games κ N v).mpr survives
    rw [empty] at mem
    exact mem
  · rintro ⟨f,sparse⟩
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro v mem
    have all := (omega_layer_iff_all_finite_games κ N v).mp mem
    exact (Nat.not_succ_le_self (f v))
      (wins_le_sparse_rank sparse (f v + 1) v (all (f v + 1)))

/-- At a threshold of uncountable cofinality, the obstruction to a sparse
natural rank has a rayless witness with finite uniform degree and arbitrarily
late exact horizons occurring with multiplicity at least κ. -/
theorem no_sparse_rank_iff_large_horizon_vertex {κ : Cardinal} (cf : ℵ₀ < κ.ord.cof)
    (G : SimpleGraph V) (rayless : ¬ OrdinalRay.HasRay G) :
    (¬ ∃ f : V → ℕ, SparseUpward κ G.neighborSet f) ↔
      ∃ v, (∀ n : ℕ, wins κ G.neighborSet n v) ∧
        #(G.neighborSet v ∩ {w | ∀ n : ℕ, wins κ G.neighborSet n w} : Set V) < ℵ₀ ∧
        ∀ n : ℕ, ∃ m, n ≤ m ∧ κ ≤ #(exactHorizonNeighbors κ G.neighborSet v m) := by
  classical
  constructor
  · intro absent
    apply rayless_horizon_fibers_of_uncountable_cofinality cf G rayless
    by_contra! failed
    exact absent (sparse_rank_of_vertexwise_loss failed)
  · rintro ⟨v,all,_⟩ ⟨f,sparse⟩
    exact (Nat.not_succ_le_self (f v))
      (wins_le_sparse_rank sparse (f v + 1) v (all (f v + 1)))

end DegreePruning

#print axioms DegreePruning.wins_le_sparse_rank
#print axioms DegreePruning.sparse_rank_of_vertexwise_loss
#print axioms DegreePruning.empty_omega_iff_sparse_rank
#print axioms DegreePruning.no_sparse_rank_iff_large_horizon_vertex
