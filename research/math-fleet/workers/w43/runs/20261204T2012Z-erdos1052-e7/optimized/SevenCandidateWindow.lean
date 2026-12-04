import SevenMersenneTail

/-!
Finite-window bounds for the residue-sensitive search. A path weight may
vary across residue classes, so the finite window must use a maximum rather
than simply evaluating its first candidate. For pure-two bottoms, all the
small candidates instead contribute a product, followed by the verified
Mersenne tail. Neither lemma assumes a particular generated certificate.
-/

namespace SevenCandidateWindow

def envelope (fallback : ℚ) (w : ℕ → ℚ) : List ℕ → ℚ
  | [] => fallback
  | q :: qs => max (w q) (envelope fallback w qs)

theorem fallback_le (fallback : ℚ) (w : ℕ → ℚ) (xs : List ℕ) :
    fallback ≤ envelope fallback w xs := by
  induction xs with
  | nil => exact le_rfl
  | cons q qs ih => exact ih.trans (le_max_right _ _)

theorem member_le {fallback : ℚ} {w : ℕ → ℚ} {xs : List ℕ} {q : ℕ}
    (hq : q ∈ xs) : w q ≤ envelope fallback w xs := by
  induction xs with
  | nil => simp at hq
  | cons p ps ih =>
    rcases List.mem_cons.mp hq with rfl | ht
    · exact le_max_left _ _
    · exact (ih ht).trans (le_max_right _ _)

theorem finite_or_tail {fallback : ℚ} {w : ℕ → ℚ} {xs : List ℕ} {q V : ℕ}
    (hsmall : q < V → q ∈ xs) (hlarge : V ≤ q → w q ≤ fallback) :
    w q ≤ envelope fallback w xs := by
  by_cases h : q < V
  · exact member_le (hsmall h)
  · exact (hlarge (Nat.le_of_not_gt h)).trans (fallback_le _ _ _)

theorem mersenne_window_product {Q S : Finset ℕ} {V : ℕ} {w : ℕ → ℚ}
    (hV : 4 ≤ V)
    (hsmall : ∀ q ∈ Q, q < V → q ∈ S)
    (hS : ∀ q ∈ S, 1 ≤ w q)
    (hpos : ∀ q ∈ Q, 0 ≤ w q)
    (hbase : ∀ q ∈ Q, V ≤ q → w q ≤ ((q : ℚ) + 1) / (q - 1))
    (hprime : ∀ q ∈ Q, q.Prime) (hthree : ∀ q ∈ Q, q ≠ 3)
    (hpower : ∀ q ∈ Q, ∃ k : ℕ, q + 1 = 2 ^ k) :
    (∏ q ∈ Q, w q) ≤ (∏ q ∈ S, w q) *
      (3 * ((V : ℚ) + 1) / (3 * (V : ℚ) - 5)) := by
  classical
  let A := Q.filter (fun q => q < V)
  let B := Q.filter (fun q => ¬ q < V)
  have hAQ : A ⊆ Q := fun q hq => (Finset.mem_filter.mp hq).1
  have hBQ : B ⊆ Q := fun q hq => (Finset.mem_filter.mp hq).1
  have hAS : A ⊆ S := fun q hq =>
    hsmall q (Finset.mem_filter.mp hq).1 (Finset.mem_filter.mp hq).2
  have hBV : ∀ q ∈ B, V ≤ q := fun q hq =>
    Nat.le_of_not_gt (Finset.mem_filter.mp hq).2
  have hAprod : (∏ q ∈ A, w q) ≤ ∏ q ∈ S, w q :=
    Finset.prod_le_prod_of_subset_of_one_le hAS
      (fun q hq => hpos q (hAQ hq)) (fun q hq _ => hS q hq)
  have hBprod : (∏ q ∈ B, w q) ≤
      3 * ((V : ℚ) + 1) / (3 * (V : ℚ) - 5) := by
    refine (Finset.prod_le_prod (fun q hq => hpos q (hBQ hq))
      (fun q hq => hbase q (hBQ hq) (hBV q hq))).trans ?_
    exact SevenMersenneTail.mersenne_tail_bound B V hV hBV
      (fun q hq => hprime q (hBQ hq)) (fun q hq => hthree q (hBQ hq))
      (fun q hq => hpower q (hBQ hq))
  rw [← Finset.prod_filter_mul_prod_filter_not Q (fun q => q < V) w]
  exact mul_le_mul hAprod hBprod
    (Finset.prod_nonneg fun q hq => hpos q (hBQ hq))
    (Finset.prod_nonneg fun q hq => zero_le_one.trans (hS q hq))

end SevenCandidateWindow

#print axioms SevenCandidateWindow.finite_or_tail
#print axioms SevenCandidateWindow.mersenne_window_product
