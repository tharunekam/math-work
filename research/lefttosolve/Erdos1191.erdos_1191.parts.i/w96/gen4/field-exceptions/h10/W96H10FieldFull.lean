import W96FiniteOrder
import W96H10FieldKeyOrder
import W96H10FieldRows0
import W96H10FieldRows6
import W96H10FieldRows12
import W96H10FieldRows18
import W96H10FieldRows24
import W96H10FieldRows30

/-! The H10 coefficient-one dyadic Sidon certificate. -/

namespace W96H10FieldFull

open W96AffineFieldGraph W96IndexedExceptions W96H10Regular
set_option maxRecDepth 4000
set_option maxHeartbeats 4000000

private theorem rows : ∀ e : Fin 34, BlockTrue (pairOK 1025 34288 inputAt exceptionalAt rankAt key lower rejects e.val) 0 1025 := by
  intro e
  fin_cases e
  · exact pair0_all
  · exact pair1_all
  · exact pair2_all
  · exact pair3_all
  · exact pair4_all
  · exact pair5_all
  · exact pair6_all
  · exact pair7_all
  · exact pair8_all
  · exact pair9_all
  · exact pair10_all
  · exact pair11_all
  · exact pair12_all
  · exact pair13_all
  · exact pair14_all
  · exact pair15_all
  · exact pair16_all
  · exact pair17_all
  · exact pair18_all
  · exact pair19_all
  · exact pair20_all
  · exact pair21_all
  · exact pair22_all
  · exact pair23_all
  · exact pair24_all
  · exact pair25_all
  · exact pair26_all
  · exact pair27_all
  · exact pair28_all
  · exact pair29_all
  · exact pair30_all
  · exact pair31_all
  · exact pair32_all
  · exact pair33_all

theorem sidon : IsSidon {x : ℕ | x ∈ marks} :=
  sidon_checked (ne := 34) (last := 34288) inputAt exceptionalAt rankAt key lower rejects
    {x : ℕ | x ∈ regular} regular_sidon (fun _ h => marks_covered h)
    (fun _ h => rejects_regular h) sortedKey_all rows

private theorem atRank_mem (i : Fin 1025) : inputAt i.val ∈ marks :=
  List.mem_map.mpr ⟨i.val, List.mem_range.mpr i.isLt, rfl⟩

private theorem point_bound (i : Fin 1025) : inputAt i.val < 11534337 := by
  have lo := (strict_of_adjacent inputAt rankStep_all).monotone (show i ≤ (Fin.last 1024) from Nat.le_of_lt_succ i.isLt)
  have last : inputAt 1024 < 11534337 := by decide +kernel
  exact lt_of_le_of_lt lo last

private theorem caps : ∀ k : Fin 11, inputAt (2 ^ k.val) ≤ 1 * (k.val + 1) * (2 ^ k.val) ^ 2 := by
  decide +kernel

theorem coefficient_one : W69Compact.Prefix (fun k => 2^k) (fun k => 1*(k+1)*(2^k)^2) 10 := by
  let f : Fin 1025 → Fin 11534337 := fun i => ⟨inputAt i.val, point_bound i⟩
  refine ⟨f, ?_, ?_, ?_⟩
  · intro i j h
    exact strict_of_adjacent inputAt rankStep_all h
  · intro i j u v eqn
    exact sidon _ (atRank_mem i) _ (atRank_mem j) _ (atRank_mem u) _ (atRank_mem v) eqn
  · intro k i hi
    change inputAt i.val ≤ 1 * (k.val + 1) * (2 ^ k.val) ^ 2
    change i.val = 2 ^ k.val at hi
    rw [hi]
    exact caps k

theorem feasible_iff_positive {H D : ℕ} (short : H ≤ 10) :
    W69Compact.Prefix (fun k => 2^k) (fun k => D*(k+1)*(2^k)^2) H ↔ 0 < D :=
  W96FiniteOrder.feasible_iff_positive_of_witness short coefficient_one


end W96H10FieldFull
