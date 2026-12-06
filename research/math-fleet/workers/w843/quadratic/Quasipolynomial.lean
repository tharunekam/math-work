import EulerBounds

/-! An unconditional quasipolynomial bound for the maximal interval covered by prime residues. -/

namespace Fleet687.Bonferroni

open Finset Nat

/-- Group all subsets of size at most d by their size. -/
theorem sum_by_card {α R : Type*} [AddCommMonoid R] (P : Finset α) (d : ℕ) (f : Finset α → R) :
    (∑ j ∈ range (d+1), ∑ T ∈ P.powersetCard j, f T) =
      ∑ T ∈ P.powerset.filter (fun T => T.card ≤ d), f T := by
  classical
  simp_rw [powersetCard_eq_filter, Finset.sum_filter]
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro T _hT
  simp [Nat.lt_succ_iff]

private theorem quotient_bounds (H D : ℕ) (hp : 0 < D) :
    (H : ℝ) / D - 1 ≤ (H / D : ℕ) ∧ ((H / D : ℕ) : ℝ) ≤ (H : ℝ) / D := by
  have rp : 0 < (D : ℝ) := by exact_mod_cast hp
  have upperN : H < (H/D+1)*D := by
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (H/D) D]
    have remainder := Nat.mod_lt H hp
    have equality := Nat.mod_add_div H D
    omega
  have upperR : (H : ℝ) / D < ((H/D : ℕ) : ℝ) + 1 :=
    (div_lt_iff₀ rp).mpr (by exact_mod_cast upperN)
  refine ⟨by linarith, (le_div_iff₀ rp).mpr ?_⟩
  exact_mod_cast Nat.div_mul_le_self H D

/-- Small prime products cost at most one rounding unit each in the lower sieve. -/
def score (H : ℕ) (T : Finset ℕ) : ℤ :=
  let q : ℤ := (H / (∏ p ∈ T, p) : ℕ)
  if Even T.card then q else -(q + 1)

private theorem score_bound (H : ℕ) (T : Finset ℕ) (positive : 0 < ∏ p ∈ T, p) :
    (H : ℝ) * ((-1 : ℝ)^T.card * subsetWeight T) - 1 ≤ (score H T : ℝ) := by
  let D := ∏ p ∈ T, p
  have weight : subsetWeight T = 1 / (D : ℝ) := by
    simp [D, subsetWeight, one_div]
  have bounds := quotient_bounds H D positive
  rcases Nat.even_or_odd T.card with h | h
  · rw [weight, h.neg_one_pow, one_mul, mul_one_div]
    simpa only [score, if_pos h, Int.cast_natCast] using bounds.1
  · rw [weight, h.neg_one_pow, neg_one_mul, mul_neg, mul_one_div]
    simp only [score, if_neg (Nat.not_even_iff_odd.mpr h), Int.cast_neg, Int.cast_add,
      Int.cast_natCast, Int.cast_one]
    linarith [bounds.2]

private theorem sum_scores (x H d : ℕ) :
    (∑ T ∈ (primesLE x).powerset.filter (fun T => T.card ≤ d), score H T) =
      ∑ j ∈ range (d+1), if Even j then lowerMoment x H j else -upperMoment x H j := by
  rw [← sum_by_card]
  apply sum_congr rfl
  intro j _hj
  by_cases e : Even j
  · rw [if_pos e]
    unfold lowerMoment
    apply sum_congr rfl
    intro T hT
    simp only [score, (mem_powersetCard.mp hT).2, if_pos e]
  · rw [if_neg e]
    unfold upperMoment
    rw [← Finset.sum_neg_distrib]
    apply sum_congr rfl
    intro T hT
    simp only [score, (mem_powersetCard.mp hT).2, if_neg e]

/-- A fully uniform covering bound at any sufficient odd truncation order.
The hypothesis on H is a single explicit bound on the rounding error. -/
theorem Y_lt_by_truncated_sieve {x H k : ℕ} (hx : 1 ≤ x)
    (order : 2*x^3 ≤ 2^(2*k+2))
    (length : 2*x*((primesLE x).powerset.filter (fun T => T.card ≤ 2*k+1)).card < H) :
    Erdos687.Y x < H := by
  classical
  let d := 2*k+1
  let F := (primesLE x).powerset.filter (fun T => T.card ≤ d)
  let w (T : Finset ℕ) := (-1 : ℝ)^T.card * subsetWeight T
  have density : 1 / (2*(x : ℝ)) ≤ ∑ T ∈ F, w T := half_density hx order
  have xp : 0 < (x : ℝ) := by exact_mod_cast (show 0 < x by omega)
  have initial : 0 < (H : ℝ) * (1 / (2*(x : ℝ))) - (F.card : ℝ) := by
    rw [mul_one_div, sub_pos, lt_div_iff₀ (by positivity)]
    have n : F.card * (2*x) < H := by simpa only [Nat.mul_comm F.card] using length
    exact_mod_cast n
  have strict : 0 < ∑ T ∈ F, (score H T : ℝ) := by
    calc
      0 < _ := initial
      _ ≤ (H : ℝ) * (∑ T ∈ F, w T) - (F.card : ℝ) :=
        sub_le_sub_right (mul_le_mul_of_nonneg_left density (Nat.cast_nonneg H)) _
      _ = ∑ T ∈ F, ((H : ℝ) * w T - 1) := by
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
        simp
      _ ≤ _ := by
        apply sum_le_sum
        intro T hT
        have sub := mem_powerset.mp (mem_filter.mp hT).1
        exact score_bound H T (Finset.prod_pos fun p hp => (prime_of_mem_primesLE (sub hp)).pos)
  have posZ : 0 < ∑ T ∈ F, score H T := by exact_mod_cast strict
  apply Y_lt_of_prime_products (k := k)
  exact (sum_scores x H d) ▸ posZ

/-- An elementary count of the number of error terms for all prime products up to order d. -/
theorem term_count (x d : ℕ) :
    ((primesLE x).powerset.filter (fun T => T.card ≤ d)).card ≤ (d+1)*(x+1)^d := by
  classical
  have sub : primesLE x ⊆ range (x+1) := by
    intro p hp
    exact mem_range.mpr (Nat.lt_succ_of_le (mem_primesLE.mp hp).1)
  have primes : (primesLE x).card ≤ x+1 := by simpa using card_le_card sub
  calc
    _ = ∑ j ∈ range (d+1), (primesLE x).card.choose j := by
      simpa using (sum_by_card (primesLE x) d (fun _ => (1 : ℕ))).symm
    _ ≤ ∑ _j ∈ range (d+1), (x+1)^d := by
      apply sum_le_sum
      intro j hj
      exact (Nat.choose_le_pow _ _).trans
        ((Nat.pow_le_pow_left primes j).trans (Nat.pow_le_pow_right (by omega) (Nat.le_of_lt_succ (mem_range.mp hj))))
    _ = _ := by simp

/-- A quasipolynomial bound for every canonical cutoff x ≥ 1. -/
theorem Y_quasipolynomial (x : ℕ) (positive : 1 ≤ x) :
    let d := 4*(x.log2+1)+1
    Erdos687.Y x < 2*x*((d+1)*(x+1)^d)+1 := by
  let k := 2*(x.log2+1)
  have enough : 2*x^3 ≤ 2^(2*k+2) := by
    calc
      _ ≤ 2*(2^(x.log2+1))^3 := Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left (Nat.lt_log2_self (n := x)).le 3)
      _ = 2^(1+(x.log2+1)*3) := by rw [pow_add 2 1 ((x.log2+1)*3), pow_mul 2 (x.log2+1) 3, pow_one]
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by dsimp [k]; omega)
  apply Y_lt_by_truncated_sieve (k := k) positive enough
  have count := term_count x (2*k+1)
  have same : 2*k+1 = 4*(x.log2+1)+1 := by dsimp [k]; omega
  rw [same] at count ⊢
  exact Nat.lt_succ_of_le (Nat.mul_le_mul_left _ count)

end Fleet687.Bonferroni

#print axioms Fleet687.Bonferroni.sum_by_card
#print axioms Fleet687.Bonferroni.Y_lt_by_truncated_sieve
#print axioms Fleet687.Bonferroni.term_count
#print axioms Fleet687.Bonferroni.Y_quasipolynomial
