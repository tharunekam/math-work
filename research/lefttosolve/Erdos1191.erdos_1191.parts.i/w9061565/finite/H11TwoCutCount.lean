import H11TwoCutValues

namespace H11TwoCutCount

open H11Obstruction (mark)
open TwoCutCertificate

def gapChoices (q : ℕ) : ℕ := mark q - mark (q-1) - 1

/-- Offsets use zero-based finite indices. The represented cut positions and
amounts are t+1, s+1, (t+1)+q+1 and b+1, respectively. -/
abbrev Choices := Σ t : Fin 8,
  Fin (gapChoices (t.val+1)) ×
    (Σ q : Fin (2048 - (t.val+1)), Fin (gapChoices (t.val+1+q.val+1)))

private theorem ruler_inc (k : ℕ) (hk : k < 2048) : mark k < mark (k+1) := by
  have hh := H11TwoCut.double_step 1 0 2 0 k (by decide) (by omega) (by decide) (by decide)
  have hz : (mark k : ℤ) < (mark (k+1) : ℤ) := by
    simpa [finalMarks, first, base, SecondCutTransport.translate] using hh
  exact_mod_cast hz

private theorem telescope (t n : ℕ) (ht : t+n ≤ 2048) :
    (∑ k ∈ Finset.range n, gapChoices (t+k+1)) + mark t + n = mark (t+n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hp := ih (by omega)
    have hg := ruler_inc (t+n) (by omega)
    rw [Finset.sum_range_succ]
    have he : gapChoices (t+n+1) = mark (t+n+1)-mark (t+n)-1 := by simp [gapChoices]
    rw [he]
    have hindex : t + (n+1) = t+n+1 := by omega
    rw [hindex]
    omega

private theorem second_count (t n : ℕ) (ht : t+n ≤ 2048) :
    (∑ k : Fin n, gapChoices (t+k.val+1)) = mark (t+n) - mark t - n := by
  rw [Fin.sum_univ_eq_sum_range (fun k => gapChoices (t+k+1))]
  have h := telescope t n ht
  omega

/-- The dependent type of order-preserving positive shortenings at two
distinct gaps, with the earlier gap at most eight, has this cardinality. -/
theorem cardinality : Fintype.card Choices = 16979676983 := by
  calc
    Fintype.card Choices = ∑ t : Fin 8, gapChoices (t.val+1) *
        (∑ q : Fin (2048-(t.val+1)), gapChoices (t.val+1+q.val+1)) := by
      simp only [Choices, Fintype.card_sigma, Fintype.card_prod, Fintype.card_fin]
    _ = ∑ t : Fin 8, gapChoices (t.val+1) *
        (mark 2048 - mark (t.val+1) - (2048-(t.val+1))) := by
      apply Finset.sum_congr rfl
      intro t _
      have he : t.val+1+(2048-(t.val+1)) = 2048 := by omega
      rw [second_count (t.val+1) (2048-(t.val+1)) (by omega), he]
    _ = 16979676983 := by decide

end H11TwoCutCount
