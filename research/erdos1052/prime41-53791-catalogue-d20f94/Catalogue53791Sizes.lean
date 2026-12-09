import Catalogue53791Exclusion

namespace Erdos1052.Catalogue53791

private def increases : List Nat → Bool
  | a :: b :: xs => decide (a < b) && increases (b :: xs)
  | _ => true

private theorem increases_pairwise : ∀ xs : List Nat, increases xs = true → xs.Pairwise (· < ·)
  | [], _ => .nil
  | [_], _ => by simp
  | a :: b :: xs, h => by
    simp only [increases, Bool.and_eq_true, decide_eq_true_eq] at h
    have tail := increases_pairwise (b :: xs) h.2
    apply List.pairwise_cons.mpr
    refine ⟨?_, tail⟩
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact h.1
    · exact Nat.lt_trans h.1 ((List.pairwise_cons.mp tail).1 c hc)

set_option maxRecDepth 10000

theorem catalogue_sizes_and_bounds :
    candidates.Nodup ∧ kept.Nodup ∧
    (∀ p ∈ candidates, p ≤ 10^12) ∧ (∀ p ∈ kept, p ≤ 10^12) := by
  have h1 := increases_pairwise candidates (by decide +kernel)
  have h2 := increases_pairwise kept (by decide +kernel)
  have check : candidates.all (fun p => decide (p ≤ 10^12)) = true := by decide +kernel
  have bounded : ∀ p ∈ candidates, p ≤ 10^12 :=
    fun p hp => of_decide_eq_true (List.all_eq_true.mp check p hp)
  exact ⟨h1.imp (fun h => Nat.ne_of_lt h), h2.imp (fun h => Nat.ne_of_lt h),
    bounded, fun p hp => bounded p (List.mem_filter.mp hp).1⟩

#print axioms catalogue_sizes_and_bounds
end Erdos1052.Catalogue53791
