import Window0
import Window1
import Window2
import Window3
import Window4
namespace E28Examples
open Finset AdditiveCombinatorics
private theorem all_chunks (b : Nat) (h : b < 20) : chunk b = true := by
  interval_cases b
  · exact chunk_0
  · exact chunk_1
  · exact chunk_2
  · exact chunk_3
  · exact chunk_4
  · exact chunk_5
  · exact chunk_6
  · exact chunk_7
  · exact chunk_8
  · exact chunk_9
  · exact chunk_10
  · exact chunk_11
  · exact chunk_12
  · exact chunk_13
  · exact chunk_14
  · exact chunk_15
  · exact chunk_16
  · exact chunk_17
  · exact chunk_18
  · exact chunk_19
theorem lower_basis_prefix : (∀ n ≤ 357, 0 < sumRep (lower.toFinset : Set ℕ) n) ∧
    (∀ n, sumRep (lower.toFinset : Set ℕ) n ≤ 8) ∧
    sumRep (lower.toFinset : Set ℕ) 12 = 8 ∧ sumRep (lower.toFinset : Set ℕ) 358 = 0 := by
  have bounds (n : ℕ) (small : n < 637) : certifiedCell n = true := by
    have b := all_chunks (n/32) (by omega)
    have key := List.all_eq_true.mp b (n%32) (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
    have eq : 32*(n/32)+n%32 = n := by omega
    simpa only [eq] using key
  simp only [certifiedCell,Bool.and_eq_true,decide_eq_true_eq,Bool.or_eq_true] at bounds
  simp only [representation_eq_hits lower distinct]
  refine ⟨?_,?_,by decide +kernel,by decide +kernel⟩
  · intro n hn
    rcases (bounds n (by omega)).2 with large | positive <;> omega
  · intro n
    by_cases small : n < 637
    · exact (bounds n small).1
    · have h : (lower.filter (fun a => decide (a ≤ n) && lower.contains (n-a))) = [] := by
        apply List.eq_nil_iff_forall_not_mem.mpr
        intro a ha
        obtain ⟨lo,cond⟩ := List.mem_filter.mp ha
        have under (x : ℕ) (hx : x ∈ lower) : x ≤ 318 := by
          simpa using List.all_eq_true.mp upper_elements x hx
        have both : a ≤ n ∧ n-a ∈ lower := by simpa using cond
        have second := both.2
        have firstBound := under a lo
        have secondBound := under _ second
        omega
      change (lower.filter (fun a => decide (a ≤ n) && lower.contains (n-a))).length ≤ 8
      rw [h]
      decide
#print axioms lower_basis_prefix
end E28Examples
