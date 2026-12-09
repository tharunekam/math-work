import AdaptivePathGameCore
import FiniteNeighbors

/-! Multiplicities of exact finite horizons at a threshold of uncountable cofinality. -/

namespace DegreePruning

open Cardinal Ordinal Set SimpleGraph
open scoped Cardinal

variable {V : Type}

def exactHorizonNeighbors (κ : Cardinal) (N : V → Set V) (v : V) (n : ℕ) : Set V :=
  {w | w ∈ N v ∧ wins κ N n w ∧ ¬ wins κ N (n+1) w}

private theorem win_mono (κ : Cardinal) (N : V → Set V) {v : V} {m n : ℕ}
    (le : m ≤ n) (alive : wins κ N n v) : wins κ N m v :=
  (wins_iff_layer κ N m v).mpr
    (antitone_layer κ N Set.univ (by exact_mod_cast le : (m : Ordinal) ≤ (n : Ordinal))
      ((wins_iff_layer κ N n v).mp alive))

private theorem finite_exit (κ : Cardinal) (N : V → Set V) {w : V} (n : ℕ)
    (alive : wins κ N n w) (lost : ¬ ∀ j, wins κ N j w) :
    ∃ m, n ≤ m ∧ wins κ N m w ∧ ¬ wins κ N (m+1) w := by
  have first (k : ℕ) : (¬ wins κ N (n+k) w) →
      ∃ m, n ≤ m ∧ wins κ N m w ∧ ¬ wins κ N (m+1) w := by
    induction k with
    | zero =>
      intro fail
      exact (fail (by simpa using alive)).elim
    | succ k ih =>
      intro fail
      by_cases previous : wins κ N (n+k) w
      · exact ⟨n+k,by omega,previous,by simpa only [Nat.add_succ] using fail⟩
      · exact ih previous
  obtain ⟨j,fail⟩ := Classical.not_forall.mp lost
  exact first j (fun tail => fail (win_mono κ N (by omega : j ≤ n+j) tail))

/-- If a root wins at all finite horizons and fewer than κ neighbors win
uniformly, then arbitrarily late exact finite horizons each occur on at
least κ distinct neighbors. No symmetry or raylessness is needed here. -/
theorem exact_horizon_fibers_of_uncountable_cofinality {κ : Cardinal}
    (cofinality : ℵ₀ < κ.ord.cof) (N : V → Set V) (v : V) (all : ∀ n, wins κ N n v)
    (few : #(N v ∩ {w | ∀ n, wins κ N n w} : Set V) < κ) (n : ℕ) :
    ∃ m, n ≤ m ∧ κ ≤ #(exactHorizonNeighbors κ N v m) := by
  classical
  have uncountable : ℵ₀ < κ := cofinality.trans_le (Ordinal.cof_ord_le κ)
  let U := N v ∩ {w | ∀ j, wins κ N j w}
  let W := N v ∩ {w | wins κ N n w}
  let T (i : ℕ) : Set V := if n ≤ i then exactHorizonNeighbors κ N v i else ∅
  have many : κ ≤ #W := by
    apply (large_iff_escapes W).mpr
    intro B small
    obtain ⟨w,edge,outside,tail⟩ := all (n+1) B small
    exact ⟨w,⟨edge,tail⟩,outside⟩
  have cover : W ⊆ (⋃ i, T i) ∪ U := by
    rintro w ⟨edge,alive⟩
    by_cases forever : ∀ j, wins κ N j w
    · exact Or.inr ⟨edge,forever⟩
    · obtain ⟨i,hi,play,stop⟩ := finite_exit κ N n alive forever
      left
      apply Set.mem_iUnion.mpr
      exact ⟨i,by simpa only [T,if_pos hi] using
        (show w ∈ exactHorizonNeighbors κ N v i from ⟨edge,play,stop⟩)⟩
  have largeUnion : κ ≤ #(⋃ i, T i) := large_of_small_exception uncountable.le few cover many
  by_contra absent
  have small (i : ℕ) : #(T i) < κ := by
    by_cases hi : n ≤ i
    · simpa only [T,if_pos hi] using
        (lt_of_not_ge (fun count : κ ≤ #(exactHorizonNeighbors κ N v i) => absent ⟨i,hi,count⟩))
    · simpa [T,hi] using (Cardinal.aleph0_pos.trans uncountable : 0 < κ)
  have indices : #ℕ < κ := by simpa using uncountable
  have countable : #ℕ < κ.ord.cof := by simpa using cofinality
  have bound : (⨆ i, #(T i)) < κ := Cardinal.iSup_lt_of_lt_cof_ord countable small
  have tooSmall : #(⋃ i, T i) < κ :=
    (Cardinal.mk_iUnion_le T).trans_lt (Cardinal.mul_lt_of_lt uncountable.le indices bound)
  exact tooSmall.not_ge largeUnion

/-- Every rayless graph with a start surviving all finite rounds contains
a surviving vertex with only finitely many uniform replies and unboundedly
many exact finite horizons of multiplicity at least κ. -/
theorem rayless_horizon_fibers_of_uncountable_cofinality {κ : Cardinal}
    (cofinality : ℵ₀ < κ.ord.cof) (G : SimpleGraph V) (rayless : ¬ OrdinalRay.HasRay G)
    (start : ∃ v, ∀ n, wins κ G.neighborSet n v) :
    ∃ v, (∀ n, wins κ G.neighborSet n v) ∧
      #(G.neighborSet v ∩ {w | ∀ n, wins κ G.neighborSet n w} : Set V) < ℵ₀ ∧
      ∀ n : ℕ, ∃ m, n ≤ m ∧ κ ≤ #(exactHorizonNeighbors κ G.neighborSet v m) := by
  have uncountable : ℵ₀ < κ := cofinality.trans_le (Ordinal.cof_ord_le κ)
  let S : Set V := {w | ∀ n, wins κ G.neighborSet n w}
  obtain ⟨v, live, fin⟩ := OrdinalRay.finite_neighbors_in_every_part G rayless S start
  have few : #(G.neighborSet v ∩ S : Set V) < ℵ₀ :=
    Cardinal.lt_aleph0_iff_set_finite.mpr (by simpa only [Set.inter_comm] using fin)
  exact ⟨v,live,few,exact_horizon_fibers_of_uncountable_cofinality cofinality G.neighborSet v live
    (few.trans uncountable)⟩

/-- The regular uncountable case of the local result. -/
theorem arbitrarily_large_exact_horizon_fibers {κ : Cardinal} (reg : κ.IsRegular)
    (uncountable : ℵ₀ < κ) (N : V → Set V) (v : V) (all : ∀ n, wins κ N n v)
    (few : #(N v ∩ {w | ∀ n, wins κ N n w} : Set V) < κ) (n : ℕ) :
    ∃ m, n ≤ m ∧ κ ≤ #(exactHorizonNeighbors κ N v m) :=
  exact_horizon_fibers_of_uncountable_cofinality (κ := κ) (by simpa only [reg.cof_ord] using uncountable) N v all few n

/-- The regular uncountable case for rayless graphs. -/
theorem rayless_forces_large_exact_horizon_fibers {κ : Cardinal} (reg : κ.IsRegular)
    (uncountable : ℵ₀ < κ) (G : SimpleGraph V) (rayless : ¬ OrdinalRay.HasRay G)
    (start : ∃ v, ∀ n, wins κ G.neighborSet n v) :
    ∃ v, (∀ n, wins κ G.neighborSet n v) ∧
      #(G.neighborSet v ∩ {w | ∀ n, wins κ G.neighborSet n w} : Set V) < ℵ₀ ∧
      ∀ n : ℕ, ∃ m, n ≤ m ∧ κ ≤ #(exactHorizonNeighbors κ G.neighborSet v m) :=
  rayless_horizon_fibers_of_uncountable_cofinality (κ := κ) (by simpa only [reg.cof_ord] using uncountable) G rayless start

end DegreePruning

#print axioms DegreePruning.exact_horizon_fibers_of_uncountable_cofinality
#print axioms DegreePruning.rayless_horizon_fibers_of_uncountable_cofinality
#print axioms DegreePruning.arbitrarily_large_exact_horizon_fibers
#print axioms DegreePruning.rayless_forces_large_exact_horizon_fibers
