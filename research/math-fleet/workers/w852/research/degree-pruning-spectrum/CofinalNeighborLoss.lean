import DegreePruning
import FiniteNeighbors

/-! Neighbor losses along a countable cofinal sequence of transfinite pruning stages. -/

namespace DegreePruning

open Cardinal Ordinal Set SimpleGraph
open scoped Cardinal

variable {V : Type}

/-- An antitone sequence of large sets with a small intersection must lose
at least κ points in arbitrarily late consecutive differences if cf(κ)>ℵ₀. -/
theorem large_differences_of_small_intersection {κ : Cardinal}
    (cf : ℵ₀ < κ.ord.cof) (S : ℕ → Set V) (decreasing : Antitone S)
    (many : ∀ n, κ ≤ #(S n)) (few : #(⋂ n, S n) < κ) (n : ℕ) :
    ∃ m, n ≤ m ∧ κ ≤ #(S m \ S (m+1) : Set V) := by
  classical
  have unc : ℵ₀ < κ := cf.trans_le (Ordinal.cof_ord_le κ)
  let D (i : ℕ) : Set V := if n ≤ i then S i \ S (i+1) else ∅
  have cover : S n ⊆ (⋃ i, D i) ∪ (⋂ i, S i) := by
    intro x hx
    by_cases all : ∀ i, x ∈ S i
    · exact Or.inr (Set.mem_iInter.mpr all)
    · obtain ⟨j,lost⟩ := Classical.not_forall.mp all
      have crosses (k : ℕ) (out : x ∉ S (n+k)) : ∃ i, n ≤ i ∧ x ∈ S i ∧ x ∉ S (i+1) := by
        induction k with
        | zero => exact (out (by simpa using hx)).elim
        | succ k ih =>
          by_cases prev : x ∈ S (n+k)
          · exact ⟨n+k, by omega, prev, by simpa only [Nat.add_succ] using out⟩
          · exact ih prev
      obtain ⟨i,after,yes,no⟩ := crosses j (fun h => lost (decreasing (by omega : j ≤ n+j) h))
      exact Or.inl (Set.mem_iUnion.mpr ⟨i, by simpa only [D, if_pos after] using
        (show x ∈ S i \ S (i+1) from ⟨yes,no⟩)⟩)
  have large := large_of_small_exception unc.le few cover (many n)
  by_contra missing
  have small (i : ℕ) : #(D i) < κ := by
    by_cases after : n ≤ i
    · simpa only [D, if_pos after] using
        (lt_of_not_ge (fun h : κ ≤ #(S i \ S (i+1) : Set V) => missing ⟨i,after,h⟩))
    · simpa [D,after] using (Cardinal.aleph0_pos.trans unc : 0 < κ)
  have index : #ℕ < κ.ord.cof := by simpa using cf
  have bound := Cardinal.iSup_lt_of_lt_cof_ord index small
  exact ((Cardinal.mk_iUnion_le D).trans_lt
    (Cardinal.mul_lt_of_lt unc.le (by simpa using unc : #ℕ < κ) bound)).not_ge large

/-- A root lost immediately after a limit stage has arbitrarily late bands
of at least κ neighbors along every countable increasing cofinal sequence.
The initial vertex set and the neighborhood relation are arbitrary. -/
theorem cofinal_neighbor_loss_bands {κ : Cardinal} (cf : ℵ₀ < κ.ord.cof)
    (N : V → Set V) (A : Set V) {δ : Ordinal} (lim : Order.IsSuccLimit δ)
    (a : ℕ → Ordinal) (incr : Monotone a) (below : ∀ n, a n < δ)
    (reaches : ∀ b < δ, ∃ n, b ≤ a n) (v : V) (alive : v ∈ layer κ N A δ)
    (dead : v ∉ layer κ N A (δ+1)) (n : ℕ) :
    ∃ m, n ≤ m ∧ κ ≤ #((N v ∩ layer κ N A (a m)) \ layer κ N A (a (m+1)) : Set V) := by
  classical
  let S (j : ℕ) : Set V := N v ∩ layer κ N A (a j)
  have dec : Antitone S := fun _ _ h => Set.inter_subset_inter_right _
    (antitone_layer κ N A (incr h))
  have many (j : ℕ) : κ ≤ #(S j) := by
    have survives : v ∈ layer κ N A (a j + 1) :=
      antitone_layer κ N A (Order.succ_le_of_lt (below j)) alive
    rw [successor_layer] at survives
    exact survives.2
  have last : #(N v ∩ layer κ N A δ : Set V) < κ := by
    apply lt_of_not_ge
    intro enough
    apply dead
    rw [successor_layer]
    exact ⟨alive,enough⟩
  have contained : (⋂ j, S j) ⊆ N v ∩ layer κ N A δ := by
    intro w hw
    have each := Set.mem_iInter.mp hw
    refine ⟨(each 0).1,?_⟩
    rw [limit_layer κ N A lim, Set.mem_iInter]
    intro b
    obtain ⟨j,hj⟩ := reaches b.val b.property
    exact antitone_layer κ N A hj (each j).2
  obtain ⟨m,after,big⟩ := large_differences_of_small_intersection cf S dec many
    ((Cardinal.mk_le_mk_of_subset contained).trans_lt last) n
  refine ⟨m,after,big.trans (Cardinal.mk_le_mk_of_subset ?_)⟩
  rintro w ⟨now,later⟩
  exact ⟨now, fun h => later ⟨now.1,h⟩⟩

/-- Every nonempty limit layer in a rayless graph has a vertex with finite
degree inside that layer and large losses along the prescribed sequence. -/
theorem rayless_limit_neighbor_loss_bands {κ : Cardinal} (cf : ℵ₀ < κ.ord.cof)
    (G : SimpleGraph V) (noRay : ¬ OrdinalRay.HasRay G) (A : Set V)
    {δ : Ordinal} (lim : Order.IsSuccLimit δ) (a : ℕ → Ordinal)
    (incr : Monotone a) (below : ∀ n, a n < δ)
    (reaches : ∀ b < δ, ∃ n, b ≤ a n) (nonempty : (layer κ G.neighborSet A δ).Nonempty) :
    ∃ v ∈ layer κ G.neighborSet A δ,
      (G.neighborSet v ∩ layer κ G.neighborSet A δ).Finite ∧
      ∀ n : ℕ, ∃ m, n ≤ m ∧ κ ≤
        #((G.neighborSet v ∩ layer κ G.neighborSet A (a m)) \
          layer κ G.neighborSet A (a (m+1)) : Set V) := by
  obtain ⟨v,live,finite⟩ := OrdinalRay.finite_neighbors_in_every_part G noRay _ nonempty
  have fin : (G.neighborSet v ∩ layer κ G.neighborSet A δ).Finite := by
    simpa only [Set.inter_comm] using finite
  have dead : v ∉ layer κ G.neighborSet A (δ+1) := by
    rw [successor_layer]
    intro keep
    exact ((Cardinal.lt_aleph0_iff_set_finite.mpr fin).trans
      (cf.trans_le (Ordinal.cof_ord_le κ))).not_ge keep.2
  exact ⟨v,live,fin,cofinal_neighbor_loss_bands cf G.neighborSet A lim a incr below reaches v live dead⟩

end DegreePruning

#print axioms DegreePruning.large_differences_of_small_intersection
#print axioms DegreePruning.cofinal_neighbor_loss_bands
#print axioms DegreePruning.rayless_limit_neighbor_loss_bands
