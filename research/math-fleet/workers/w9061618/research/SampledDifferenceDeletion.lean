import ForbiddenDifferenceDeletion
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Sampling before deleting forbidden Sidon differences

In a finite Sidon block, a positive difference determines its unique ordered
pair of endpoints. Among all fixed-size subsets, count the samples containing
that pair and average over forbidden differences. Deleting one upper endpoint
per realized difference then yields a sample disjoint from the forbidden
difference set. The application glues two Sidon blocks in separated sum bands.
-/

namespace DenseSidon.Blocks

open DenseSidon.Greedy
open scoped BigOperators Classical

/-- Uniformly sampling `k` vertices of a Sidon block realizes a fixed positive
difference in at most `choose (|Q|-2) (k-2)` of the samples: that difference
has at most one pair of endpoints in the full block. -/
theorem count_samples_realizing_difference (Q : Finset ℕ) {k : ℕ} (two : 2 ≤ k)
    (qs : Sidon (fun x => x ∈ Q)) (t : ℕ) :
    ((Q.powersetCard k).filter (fun T => positiveDifference (fun x => x ∈ T) t)).card ≤
      (Q.card - 2).choose (k - 2) := by
  classical
  by_cases hit : positiveDifference (fun x => x ∈ Q) t
  · obtain ⟨a, b, ha, hb, ab, delta⟩ := hit
    let pair : Finset ℕ := {a, b}
    have pairCard : pair.card = 2 := by simp [pair, ne_of_lt ab]
    have pairSubset {T : Finset ℕ} (first : a ∈ T) (second : b ∈ T) : pair ⊆ T := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | singleton
      · exact first
      · rcases Finset.mem_singleton.mp singleton with rfl
        exact second
    have pairSub : pair ⊆ Q := pairSubset ha hb
    have same : (Q.powersetCard k).filter (fun T => positiveDifference (fun x => x ∈ T) t) =
        (Q.powersetCard k).filter (fun T => pair ⊆ T) := by
      ext T
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨hT, u, v, hu, hv, uv, diff⟩
        have sub := (Finset.mem_powersetCard.mp hT).1
        obtain ⟨h₁, h₂⟩ := (sidon_iff_unique_positive_differences _).mp qs a b u v
          ha hb (sub hu) (sub hv) ab uv (delta.trans diff.symm)
        subst u
        subst v
        exact ⟨hT, pairSubset hu hv⟩
      · rintro ⟨hT, ends⟩
        exact ⟨hT, a, b, ends (by simp [pair]), ends (by simp [pair]), ab, delta⟩
    rw [same, Finset.card_filter_powersetCard_subset pair Q k pairSub (by omega), pairCard]
  · have zero : ((Q.powersetCard k).filter
        (fun T => positiveDifference (fun x => x ∈ T) t)).card = 0 := by
      apply Finset.card_filter_eq_zero_iff.mpr
      intro T hT occ
      obtain ⟨a, b, ha, hb, ab, delta⟩ := occ
      have sub := (Finset.mem_powersetCard.mp hT).1
      exact hit ⟨a, b, sub ha, sub hb, ab, delta⟩
    rw [zero]
    exact Nat.zero_le _

/-- Sample a fixed-size subset before pruning. This remains effective when
there are more forbidden differences than vertices in the full block. -/
theorem prune_forbidden_by_sampling (Q D : Finset ℕ) {k b : ℕ}
    (two : 2 ≤ k) (fits : k ≤ Q.card) (qs : Sidon (fun x => x ∈ Q))
    (budget : D.card * (Q.card - 2).choose (k - 2) ≤ b * Q.card.choose k) :
    ∃ R : Finset ℕ, R ⊆ Q ∧ k ≤ R.card + b ∧ Sidon (fun x => x ∈ R) ∧
      ∀ t ∈ D, ¬positiveDifference (fun x => x ∈ R) t := by
  classical
  let samples := Q.powersetCard k
  let occurs (T : Finset ℕ) (t : ℕ) := positiveDifference (fun x => x ∈ T) t
  let bad (T : Finset ℕ) := D.filter (occurs T)
  have count : (∑ T ∈ samples, (bad T).card) =
      ∑ t ∈ D, (samples.filter (fun T => occurs T t)).card := by
    simp only [bad, Finset.card_filter]
    exact Finset.sum_comm
  have limit : (∑ T ∈ samples, (bad T).card) ≤ ∑ _T ∈ samples, b := calc
    _ = _ := count
    _ ≤ ∑ _t ∈ D, (Q.card - 2).choose (k - 2) :=
      Finset.sum_le_sum fun t _ => count_samples_realizing_difference Q two qs t
    _ = D.card * (Q.card - 2).choose (k - 2) := by simp
    _ ≤ b * Q.card.choose k := budget
    _ = ∑ _T ∈ samples, b := by simp [samples, Finset.card_powersetCard, Nat.mul_comm]
  obtain ⟨T, hT, cheap⟩ := Finset.exists_le_of_sum_le
    (Finset.powersetCard_nonempty.mpr fits) limit
  obtain ⟨sub, size⟩ := Finset.mem_powersetCard.mp hT
  have ts : Sidon (fun x => x ∈ T) := by
    intro a b c d ha hb hc hd
    exact qs a b c d (sub ha) (sub hb) (sub hc) (sub hd)
  obtain ⟨R, portion, kept, rs, avoid⟩ := prune_forbidden_differences T (bad T) ts
  refine ⟨R, portion.trans sub, by omega, rs, ?_⟩
  intro t ht occ
  obtain ⟨a, b, ha, hb, ab, delta⟩ := occ
  exact avoid t (Finset.mem_filter.mpr ⟨ht, a, b, portion ha, portion hb, ab, delta⟩)
    ⟨a, b, ha, hb, ab, delta⟩

/-- The same sampling budget, written only in counts of unordered pairs. -/
theorem prune_forbidden_by_pair_budget (Q D : Finset ℕ) {k b : ℕ}
    (two : 2 ≤ k) (fits : k ≤ Q.card) (qs : Sidon (fun x => x ∈ Q))
    (budget : D.card * k.choose 2 ≤ b * Q.card.choose 2) :
    ∃ R : Finset ℕ, R ⊆ Q ∧ k ≤ R.card + b ∧ Sidon (fun x => x ∈ R) ∧
      ∀ t ∈ D, ¬positiveDifference (fun x => x ∈ R) t := by
  apply prune_forbidden_by_sampling Q D two fits qs
  have identity := Nat.choose_mul (n := Q.card) (k := k) (s := 2) two
  have cancel : (D.card * (Q.card - 2).choose (k - 2)) * Q.card.choose 2 ≤
      (b * Q.card.choose k) * Q.card.choose 2 := calc
    _ = D.card * (Q.card.choose 2 * (Q.card - 2).choose (k - 2)) := by ac_rfl
    _ = D.card * (Q.card.choose k * k.choose 2) := by rw [identity]
    _ = (D.card * k.choose 2) * Q.card.choose k := by ac_rfl
    _ ≤ (b * Q.card.choose 2) * Q.card.choose k := Nat.mul_le_mul_right _ budget
    _ = _ := by ac_rfl
  exact le_of_not_gt fun h => (not_lt_of_ge cancel)
    (Nat.mul_lt_mul_of_pos_right h (Nat.choose_pos (two.trans fits)))

/-- Inside separated sum bands, a sample of `k` upper vertices loses at most
`b` points if the product of the lower and sampled pair counts fits the budget. -/
theorem glue_after_sampling_differences (P Q : Finset ℕ) {lo hi lo' hi' k b : ℕ}
    (ps : Sidon (fun x => x ∈ P)) (qs : Sidon (fun x => x ∈ Q))
    (old : ∀ a ∈ P, lo ≤ a ∧ a ≤ hi) (new : ∀ a ∈ Q, lo' ≤ a ∧ a ≤ hi')
    (firstGap : hi+hi < lo+lo') (secondGap : hi+hi' < lo'+lo')
    (two : 2 ≤ k) (fits : k ≤ Q.card)
    (budget : P.card.choose 2 * k.choose 2 ≤ b * Q.card.choose 2) :
    ∃ R : Finset ℕ, R ⊆ Q ∧ k ≤ R.card + b ∧ Sidon (fun x => x ∈ P ∨ x ∈ R) := by
  obtain ⟨R, sub, kept, rs, avoid⟩ := prune_forbidden_by_pair_budget Q (differenceSet P)
    two fits qs (by simpa only [differenceSet_card_of_sidon P ps] using budget)
  refine ⟨R, sub, kept, sidon_union_of_separated_sum_bands ps rs old
    (fun z hz => new z (sub hz)) firstGap secondGap ?_⟩
  intro t lower upper
  exact avoid t ((mem_differenceSet P t).mpr lower) upper

private theorem choose_pair_le_square (t : ℕ) : t.choose 2 ≤ t*t := by
  rw [Nat.choose_two_right]
  exact (Nat.div_le_self _ _).trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _))

private theorem square_le_choose_pair (t : ℕ) : t*t ≤ (2*t+1).choose 2 := by
  have eq := Nat.add_one_mul_choose_eq (2*t) 1
  simp only [Nat.choose_one_right, show 1+1=2 by decide] at eq
  nlinarith

/-- If the upper block has at least `4*m*s+1` points, keep at least `s²`
of them, where `m` is the lower block size and `1 ≤ s ≤ m`. -/
theorem glue_square_sample (P Q : Finset ℕ) {lo hi lo' hi' s : ℕ}
    (ps : Sidon (fun x => x ∈ P)) (qs : Sidon (fun x => x ∈ Q))
    (old : ∀ a ∈ P, lo ≤ a ∧ a ≤ hi) (new : ∀ a ∈ Q, lo' ≤ a ∧ a ≤ hi')
    (firstGap : hi+hi < lo+lo') (secondGap : hi+hi' < lo'+lo')
    (positive : 1 ≤ s) (sm : s ≤ P.card) (space : 4*P.card*s+1 ≤ Q.card) :
    ∃ R : Finset ℕ, R ⊆ Q ∧ s*s ≤ R.card ∧ Sidon (fun x => x ∈ P ∨ x ∈ R) := by
  let k := 2*(s*s)
  have square : 1 ≤ s*s := by simpa using Nat.mul_le_mul positive positive
  have upper : s*s ≤ P.card*s := Nat.mul_le_mul_right s sm
  have room : 4*(P.card*s)+1 ≤ Q.card := by simpa only [Nat.mul_assoc] using space
  have fits : k ≤ Q.card := by dsimp [k]; omega
  have capacity : (2*(P.card*s))*(2*(P.card*s)) ≤ Q.card.choose 2 :=
    (square_le_choose_pair _).trans (Nat.choose_le_choose 2 (by
      calc
        2*(2*(P.card*s))+1 = 4*P.card*s+1 := by ring
        _ ≤ Q.card := space))
  have budget : P.card.choose 2 * k.choose 2 ≤ (s*s) * Q.card.choose 2 := calc
    _ ≤ (P.card*P.card) * (k*k) :=
      Nat.mul_le_mul (choose_pair_le_square _) (choose_pair_le_square _)
    _ = (s*s) * ((2*(P.card*s))*(2*(P.card*s))) := by dsimp [k]; ring
    _ ≤ _ := Nat.mul_le_mul_left _ capacity
  obtain ⟨R, sub, kept, rs⟩ := glue_after_sampling_differences P Q ps qs old new
    firstGap secondGap (show 2 ≤ k by dsimp [k]; omega) fits budget
  exact ⟨R, sub, by dsimp [k] at kept; omega, rs⟩

end DenseSidon.Blocks

#print axioms DenseSidon.Blocks.count_samples_realizing_difference
#print axioms DenseSidon.Blocks.prune_forbidden_by_sampling
#print axioms DenseSidon.Blocks.prune_forbidden_by_pair_budget
#print axioms DenseSidon.Blocks.glue_after_sampling_differences
#print axioms DenseSidon.Blocks.glue_square_sample
