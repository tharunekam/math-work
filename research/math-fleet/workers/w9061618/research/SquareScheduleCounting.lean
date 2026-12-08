import Mathlib.Data.Nat.Log
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
An interval count for exceptional exponents gives a logarithmic bound at arbitrary cutoffs
by partitioning consecutive dyadic bands.
-/

namespace DenseSidon.WindowEnergy

/-- Fast schedule indices in the half-open integer interval (J,K]. -/
def active (d : ℕ → ℕ) (r J K : ℕ) : Finset ℕ :=
  (Finset.Ioc J K).filter (fun j => 2 < d j ∧ j * j ≤ r * d j)

private theorem mem_active {d : ℕ → ℕ} {r J K j : ℕ} :
    j ∈ active d r J K ↔ J < j ∧ j ≤ K ∧ 2 < d j ∧ j * j ≤ r * d j := by
  simp only [active, Finset.mem_filter, Finset.mem_Ioc, and_assoc]

private theorem split_count (d : ℕ → ℕ) (r J P K : ℕ) :
    (active d r J K).card ≤ (active d r J P).card + (active d r P K).card := by
  have sub : active d r J K ⊆ active d r J P ∪ active d r P K := by
    intro j hj
    obtain ⟨hjJ, hjK, hd, fast⟩ := mem_active.mp hj
    by_cases left : j ≤ P
    · exact Finset.mem_union_left _ (mem_active.mpr ⟨hjJ, left, hd, fast⟩)
    · exact Finset.mem_union_right _ (mem_active.mpr ⟨by omega, hjK, hd, fast⟩)
  exact (Finset.card_le_card sub).trans (Finset.card_union_le _ _)

/-- The three subintervals have squared endpoint ratios at most two. -/
theorem dyadic_band (d : ℕ → ℕ) (r limit : ℕ)
    (localBound : ∀ J K : ℕ, 1 ≤ J → J ≤ K → K ^ 2 ≤ 2 * J ^ 2 →
      (active d r J K).card < limit) (p : ℕ) :
    (active d r (4 * p) (8 * p)).card ≤ 3 * limit := by
  by_cases hp : 0 < p
  · have firstBand := localBound (4*p) (5*p) (by omega) (by omega)
      (by nlinarith [Nat.zero_le (p*p)])
    have secondBand := localBound (5*p) (6*p) (by omega) (by omega)
      (by nlinarith [Nat.zero_le (p*p)])
    have thirdBand := localBound (6*p) (8*p) (by omega) (by omega)
      (by nlinarith [Nat.zero_le (p*p)])
    have lo := split_count d r (4*p) (5*p) (8*p)
    have hi := split_count d r (5*p) (6*p) (8*p)
    omega
  · have hz : p = 0 := by omega
    subst p
    simp [active]

theorem dyadic_count (d : ℕ → ℕ) (r limit : ℕ)
    (localBound : ∀ J K : ℕ, 1 ≤ J → J ≤ K → K ^ 2 ≤ 2 * J ^ 2 →
      (active d r J K).card < limit) (t : ℕ) :
    (active d r 4 (4 * 2 ^ t)).card ≤ (3 * limit) * t := by
  induction t with
  | zero => simp [active]
  | succ t ih =>
    have band := dyadic_band d r limit localBound (2 ^ t)
    have next : 4 * 2 ^ (t + 1) = 8 * 2 ^ t := by rw [pow_succ]; ring
    rw [next]
    calc
      (active d r 4 (8 * 2 ^ t)).card ≤
          (active d r 4 (4 * 2 ^ t)).card + (active d r (4 * 2 ^ t) (8 * 2 ^ t)).card :=
        split_count d r 4 (4 * 2 ^ t) (8 * 2 ^ t)
      _ ≤ (3 * limit) * t + 3 * limit := Nat.add_le_add ih band
      _ = (3 * limit) * (t + 1) := by ring

/-- Explicit logarithmic count for a general natural endpoint. -/
theorem count_le_ceiling_log (d : ℕ → ℕ) (r limit : ℕ)
    (localBound : ∀ J K : ℕ, 1 ≤ J → J ≤ K → K ^ 2 ≤ 2 * J ^ 2 →
      (active d r J K).card < limit) (K : ℕ) :
    (active d r 4 K).card ≤ (3 * limit) * Nat.clog 2 K := by
  have hK : K ≤ 2 ^ Nat.clog 2 K := Nat.le_pow_clog (by decide) K
  have sub : active d r 4 K ⊆ active d r 4 (4 * 2 ^ Nat.clog 2 K) := by
    intro j hj
    obtain ⟨lo, hi, hd, fast⟩ := mem_active.mp hj
    exact mem_active.mpr ⟨lo, by omega, hd, fast⟩
  exact (Finset.card_le_card sub).trans (dyadic_count d r limit localBound (Nat.clog 2 K))

end DenseSidon.WindowEnergy

#print axioms DenseSidon.WindowEnergy.dyadic_band
#print axioms DenseSidon.WindowEnergy.dyadic_count
#print axioms DenseSidon.WindowEnergy.count_le_ceiling_log
