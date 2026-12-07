import CofinalBucketSequence
import Mathlib.SetTheory.Cardinal.Pigeonhole

/-! A countable cover of an uncountable set yields a full piece or a sequence
of distinct, nonempty pieces which stays cofinal along any infinite subsequence. -/

namespace OrdinalRay

open Cardinal Set
open scoped Cardinal

/-- No cardinal strictly below an uncountable union can bound all the
members of a countable cover. The inequality in the conclusion is strict. -/
theorem unbounded_sizes_of_countable_cover {X : Type} (large : ℵ₀ < #X)
    (S : ℕ → Set X) (cover : ∀ x, ∃ n, x ∈ S n) :
    ∀ c < #X, ∃ n, c < #(S n) := by
  classical
  intro c hc
  by_contra none
  have small (n : ℕ) : #(S n) ≤ c := le_of_not_gt (fun h => none ⟨n, h⟩)
  have all : (Set.univ : Set X) ⊆ ⋃ n, S n := fun x _ => Set.mem_iUnion.mpr (cover x)
  have bound : #(⋃ n, S n) ≤ max ℵ₀ c := (Cardinal.mk_iUnion_le _).trans
    (Cardinal.mul_le_of_le (le_max_left _ _) (by simp)
      (ciSup_le' fun n => (small n).trans (le_max_right _ _)))
  have total : #X ≤ max ℵ₀ c := by
    simpa only [Cardinal.mk_univ] using (Cardinal.mk_le_mk_of_subset all).trans bound
  exact (max_lt large hc).not_ge total

/-- In the absence of a full piece, choose distinct nonempty pieces of
strictly increasing sizes which eventually exceed every smaller cardinal. -/
theorem full_piece_or_increasing_cover {X : Type} (large : ℵ₀ < #X)
    (S : ℕ → Set X) (cover : ∀ x, ∃ n, x ∈ S n) :
    (∃ n, #X ≤ #(S n)) ∨ ∃ pick : ℕ ↪ ℕ,
      (∀ n, (S (pick n)).Nonempty) ∧
      (∀ i j, i < j → #(S (pick i)) < #(S (pick j))) ∧
      ∀ c < #X, ∃ N : ℕ, ∀ n ≥ N, c < #(S (pick n)) := by
  classical
  by_cases full : ∃ n, #X ≤ #(S n)
  · exact Or.inl full
  right
  have small (n : ℕ) : #(S n) < #X := lt_of_not_ge (fun hn => full ⟨n, hn⟩)
  have unbounded := unbounded_sizes_of_countable_cover large S cover
  have joint (i j : ℕ) : ∃ k, #(S i) < #(S k) ∧ #(S j) < #(S k) := by
    obtain ⟨k, bigger⟩ := unbounded (max #(S i) #(S j)) (max_lt (small i) (small j))
    exact ⟨k, lt_of_le_of_lt (le_max_left _ _) bigger, lt_of_le_of_lt (le_max_right _ _) bigger⟩
  obtain ⟨pick, strict, dominates, inj⟩ :=
    cofinal_sequence_of_joint_upper_terms (· < ·) (fun h k => lt_trans h k)
      (fun a => lt_irrefl a) (fun n => #(S n)) joint
  refine ⟨⟨pick, fun {_ _} h => inj _ _ h⟩, ?_, strict, ?_⟩
  · intro n
    have positive : 0 < #(S (pick n)) := lt_of_le_of_lt (show (0 : Cardinal) ≤ #(S n) from bot_le) (dominates n n le_rfl)
    obtain ⟨x⟩ := Cardinal.mk_ne_zero_iff.mp positive.ne'
    exact ⟨x.val, x.property⟩
  · intro c hc
    obtain ⟨N, big⟩ := unbounded c hc
    exact ⟨N, fun n hn => big.trans (dominates N n hn)⟩

end OrdinalRay

#print axioms OrdinalRay.unbounded_sizes_of_countable_cover
#print axioms OrdinalRay.full_piece_or_increasing_cover
