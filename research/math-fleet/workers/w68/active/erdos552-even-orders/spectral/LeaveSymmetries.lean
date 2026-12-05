import W18Defect
import Mathlib

namespace W68LeaveSymmetry

open SimpleGraph Finset Matrix W18Defect

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- W18's integer adjacency-square identity determines every entry up to
the degree and adjacency in the zero-codegree leave. -/
theorem square_entry_by_leave {k : ℕ} (reg : ∀ i, G.degree i = k)
    (free : ¬ (cycleGraph 4).IsContained G) (i j : V) :
    (G.adjMatrix ℤ * G.adjMatrix ℤ) i j + (defectGraph G).adjMatrix ℤ i j =
      (if i = j then (k : ℤ) - 1 else 0) + 1 := by
  have h := congrArg (fun M : Matrix V V ℤ => M i j) (square_add_defect_of_c4free G free)
  by_cases hij : i = j
  · subst j
    simpa [Matrix.add_apply, reg] using h
  · simpa [Matrix.add_apply, Matrix.diagonal_apply_ne _ hij, hij] using h

/-- Every automorphism of the leave preserves the integer adjacency square
entry by entry. -/
theorem square_invariant {k : ℕ} (reg : ∀ i, G.degree i = k)
    (free : ¬ (cycleGraph 4).IsContained G) (σ : defectGraph G ≃g defectGraph G) (i j : V) :
    (G.adjMatrix ℤ * G.adjMatrix ℤ) (σ i) (σ j) = (G.adjMatrix ℤ * G.adjMatrix ℤ) i j := by
  have hA := square_entry_by_leave G reg free (σ i) (σ j)
  have hB := square_entry_by_leave G reg free i j
  have hD : (defectGraph G).adjMatrix ℤ (σ i) (σ j) = (defectGraph G).adjMatrix ℤ i j := by
    simp only [SimpleGraph.adjMatrix_apply, σ.map_adj_iff]
  rw [hD] at hA
  by_cases hij : i = j
  · subst j
    simp only [if_pos rfl] at hA hB
    omega
  · simp only [if_neg hij, if_neg (fun h => hij (σ.injective h))] at hA hB
    omega

/-- Count two-step paths over any semiring, including the prime field. -/
theorem square_entry_over (R : Type*) [Semiring R] (i j : V) :
    (G.adjMatrix R * G.adjMatrix R) i j = (Fintype.card (G.commonNeighbors i j) : R) := by
  simp only [SimpleGraph.adjMatrix_mul_apply, SimpleGraph.adjMatrix_apply]
  rw [← Set.toFinset_card]
  have hset : (G.commonNeighbors i j).toFinset =
      (G.neighborFinset i).filter (fun u => G.Adj u j) := by
    ext u
    simp [SimpleGraph.mem_commonNeighbors, SimpleGraph.adj_comm]
  rw [hset]
  simp

/-- The integer leave symmetry transports to each coefficient semiring. -/
theorem square_invariant_over (R : Type*) [Semiring R] {k : ℕ} (reg : ∀ i, G.degree i = k)
    (free : ¬ (cycleGraph 4).IsContained G) (σ : defectGraph G ≃g defectGraph G) (i j : V) :
    (G.adjMatrix R * G.adjMatrix R) (σ i) (σ j) = (G.adjMatrix R * G.adjMatrix R) i j := by
  have h := square_invariant G reg free σ i j
  rw [W18Defect.square_entry, W18Defect.square_entry] at h
  have cards : Fintype.card (G.commonNeighbors (σ i) (σ j)) = Fintype.card (G.commonNeighbors i j) := by
    exact_mod_cast h
  rw [square_entry_over, square_entry_over, cards]

section Translation

variable {Γ : Type*} [AddCommGroup Γ] [Fintype Γ] [DecidableEq Γ]

/-- If the leave admits all translations, entries of the squared adjacency
matrix depend only on the difference of their indices, in every characteristic. -/
theorem circulant_square_of_leave (F : SimpleGraph Γ) [DecidableRel F.Adj]
    (R : Type*) [Semiring R] {k : ℕ} (reg : ∀ i, F.degree i = k)
    (free : ¬ (cycleGraph 4).IsContained F)
    (shift : ∀ t : Γ, defectGraph F ≃g defectGraph F)
    (acts : ∀ t i : Γ, shift t i = i + t) :
    ∃ row : Γ → R, F.adjMatrix R * F.adjMatrix R = Matrix.of (fun i j => row (i - j)) := by
  refine ⟨fun i => (F.adjMatrix R * F.adjMatrix R) i 0, ?_⟩
  ext i j
  have h := square_invariant_over F R reg free (shift (-j)) i j
  simpa [acts, sub_eq_add_neg] using h.symm

/-- A finite translation-invariant graph on an abelian group with at least
three neighbors at zero contains the parallelogram on two nonopposite steps. -/
theorem c4_of_translation (F : SimpleGraph Γ) [DecidableRel F.Adj] (degree : 3 ≤ F.degree 0)
    (translate : ∀ t i j : Γ, F.Adj i j → F.Adj (i + t) (j + t)) :
    (cycleGraph 4).IsContained F := by
  have cap : 3 ≤ (F.neighborFinset 0).card := by rwa [F.card_neighborFinset_eq_degree]
  obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < (F.neighborFinset 0).card)
  have pair : ({x, -x} : Finset Γ).card ≤ 2 := by
    have h := Finset.card_insert_le x ({-x} : Finset Γ)
    simpa using h
  obtain ⟨y, hy, hnot⟩ := Finset.exists_mem_notMem_of_card_lt_card (lt_of_le_of_lt pair
    (by omega : 2 < (F.neighborFinset 0).card))
  have hxy : x ≠ y := by
    intro h
    exact hnot (by simp [h])
  have hneg : y ≠ -x := by
    intro h
    exact hnot (by simp [h])
  have hab : (0 : Γ) ≠ x + y := by
    intro h
    apply hneg
    calc
      y = -x + (x + y) := by abel
      _ = -x := by rw [← h, add_zero]
  have ox := (F.mem_neighborFinset 0 x).mp hx
  have oy := (F.mem_neighborFinset 0 y).mp hy
  have tx : F.Adj (x + y) x := by simpa only [zero_add, add_comm y x] using (translate x 0 y oy).symm
  have ty : F.Adj (x + y) y := by simpa only [zero_add] using (translate y 0 x ox).symm
  exact W18Counting.cycle_four_of_two_common F hab hxy ox tx oy ty

/-- Translation invariance of the zero-one adjacency matrix suffices to
recover the graph-theoretic four-cycle over any nontrivial semiring. -/
theorem c4_of_circulant_matrix (F : SimpleGraph Γ) [DecidableRel F.Adj]
    (R : Type*) [Semiring R] [Nontrivial R] (degree : 3 ≤ F.degree 0)
    (invariant : ∀ t i j : Γ, F.adjMatrix R (i + t) (j + t) = F.adjMatrix R i j) :
    (cycleGraph 4).IsContained F := by
  apply c4_of_translation F degree
  intro t i j hij
  by_contra missed
  have he := invariant t i j
  simp [SimpleGraph.adjMatrix_apply, missed, hij] at he

end Translation

end W68LeaveSymmetry
