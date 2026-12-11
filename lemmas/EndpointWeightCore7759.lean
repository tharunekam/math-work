import lemmas.EndpointGapInvolution3727
import lemmas.DecreasingPairWeight7759
import Std
import Init.Data.Nat.Sqrt

/-!
# Canonical finite endpoint weights

The endpoint consistency and mark predicates are imported unchanged from
session 3727. These lists enumerate exactly positive labels 1 through N and
positive marked endpoints through N. The statistics are the integer sums
in the W96/6b31 finite regularity argument.

Session: sess-20261211-2243-7759.
-/

namespace EndpointWeightCore7759

open EndpointGapInvolution

/-- Positive labels through the horizon, each appearing once. -/
def positiveLabels (N : Nat) : List Nat := (List.range N).map Nat.succ

/-- Actual integer endpoint weight at a natural horizon. -/
def weight (N a : Nat) : Nat := Nat.sqrt (N / a)

/-- The canonical finite endpoint sum; label zero is excluded. -/
def endpointMass (b : Nat → Nat) (N : Nat) : Nat :=
  ((positiveLabels N).map (fun d => weight N (b d))).sum

/-- Positive canonical marks through N, in increasing numerical order. -/
noncomputable def markPrefix (b : Nat → Nat) (N : Nat) : List Nat := by
  classical
  exact (List.range (N + 1)).filter (fun x => decide (0 < x ∧ Mark b x))

/-- Number of positive marked endpoints through N. -/
noncomputable def population (b : Nat → Nat) (N : Nat) : Nat :=
  (markPrefix b N).length

/-- Sum of the actual weights of the positive marks through N. -/
noncomputable def markWeight (b : Nat → Nat) (N : Nat) : Nat :=
  ((markPrefix b N).map (weight N)).sum

/-- The positive label list contains exactly the integers from one through N. -/
theorem mem_positiveLabels {N d : Nat} :
    d ∈ positiveLabels N ↔ 0 < d ∧ d ≤ N := by
  constructor
  · intro hd
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hd
    have h := List.mem_range.mp hk
    exact ⟨by omega, by omega⟩
  · intro ⟨hp, hn⟩
    exact List.mem_map.mpr ⟨d - 1, List.mem_range.mpr (by omega), by omega⟩

/-- Mapping a list without duplicates by an injection on its members preserves
the absence of duplicates. No global injectivity premise is imposed. -/
theorem nodup_map_of_injective_on {α β : Type} (f : α → β) (xs : List α)
    (hx : xs.Nodup)
    (hf : ∀ a ∈ xs, ∀ b ∈ xs, f a = f b → a = b) :
    (xs.map f).Nodup := by
  apply List.pairwise_map.mpr
  exact List.Pairwise.imp_of_mem (fun ha hb hne he => hne (hf _ ha _ hb he)) hx

/-- Each positive label occurs exactly once in its finite enumeration. -/
theorem positiveLabels_nodup (N : Nat) : (positiveLabels N).Nodup :=
  nodup_map_of_injective_on Nat.succ (List.range N) List.nodup_range
    (fun _ _ _ _ he => Nat.succ.inj he)

/-- The finite mark enumeration has exactly the original mark predicate. -/
theorem mem_markPrefix {b : Nat → Nat} {N x : Nat} :
    x ∈ markPrefix b N ↔ 0 < x ∧ x ≤ N ∧ Mark b x := by
  classical
  simp only [markPrefix, List.mem_filter, List.mem_range, decide_eq_true_eq]
  constructor
  · rintro ⟨hn, hp, hm⟩
    exact ⟨hp, by omega, hm⟩
  · rintro ⟨hp, hn, hm⟩
    exact ⟨by omega, hp, hm⟩

/-- The ordinary range enumeration is strictly increasing. -/
theorem range_increasing (N : Nat) : (List.range N).Pairwise (fun x y => x < y) := by
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj hij
  simpa only [List.getElem_range] using hij

/-- The original marked endpoints are enumerated in strictly increasing order. -/
theorem markPrefix_increasing (b : Nat → Nat) (N : Nat) :
    (markPrefix b N).Pairwise (fun x y => x < y) := by
  classical
  exact List.Pairwise.filter (fun x => decide (0 < x ∧ Mark b x))
    (range_increasing (N + 1))

/-- The original marked endpoints appear without repetitions. -/
theorem markPrefix_nodup (b : Nat → Nat) (N : Nat) : (markPrefix b N).Nodup := by
  classical
  exact List.Pairwise.filter (fun x => decide (0 < x ∧ Mark b x)) List.nodup_range

/-- Natural division makes the zero-denominator endpoint weight zero. -/
theorem weight_zero_denominator (N : Nat) : weight N 0 = 0 := by
  simp [weight, Nat.sqrt.eq_def]

/-- Removing one occurrence splits its nonnegative weight off from the sum. -/
theorem sum_map_erase_of_mem {α : Type} [BEq α] [LawfulBEq α]
    (w : α → Nat) (a : α) (ys : List α) : a ∈ ys →
      (ys.map w).sum = w a + ((ys.erase a).map w).sum := by
  classical
  induction ys with
  | nil => simp
  | cons b bs ih =>
    intro ha
    by_cases hba : b = a
    · subst b
      simp only [List.erase_cons_head, List.map_cons, List.sum_cons]
    · have hbeq : ¬ (b == a) = true := by simpa only [beq_iff_eq] using hba
      have ht : a ∈ bs := by
        cases List.mem_cons.mp ha with
        | inl he => exact False.elim (hba he.symm)
        | inr hm => exact hm
      have hs := ih ht
      simp only [List.erase_cons_tail hbeq, List.map_cons, List.sum_cons]
      omega

/-- A duplicate-free subcollection has at most the total nonnegative weight of
its containing list, even if the containing list has repetitions. -/
theorem sum_map_le_of_nodup_subset {α : Type} [BEq α] [LawfulBEq α]
    (w : α → Nat) (xs ys : List α) : xs.Nodup →
      (∀ a ∈ xs, a ∈ ys) → (xs.map w).sum ≤ (ys.map w).sum := by
  classical
  induction xs generalizing ys with
  | nil => intro _ _; simp
  | cons a xs ih =>
    intro hx hsub
    have hn := List.nodup_cons.mp hx
    have ha := hsub a (by simp)
    have ht : ∀ b ∈ xs, b ∈ ys.erase a := by
      intro b hb
      have hba : b ≠ a := by
        intro he
        subst b
        exact hn.1 hb
      exact (List.mem_erase_of_ne hba).mpr (hsub b (by simp [hb]))
    have hs := ih (ys.erase a) hn.2 ht
    have he := sum_map_erase_of_mem w a ys ha
    simp only [List.map_cons, List.sum_cons]
    omega

end EndpointWeightCore7759
