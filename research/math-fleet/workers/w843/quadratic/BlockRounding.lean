import Quasipolynomial
import BlockSupport

/-! Transfer a finitely supported signed lower sieve to the canonical covering length. -/

namespace Fleet687.Bonferroni

open Finset Nat

/-- The primes at which a site meets the prescribed residue assignment. -/
def hitSet (x : ℕ) (a : ℕ → ℕ) (n : ℕ) : Finset ℕ :=
  (primesLE x).filter (fun p => n % p = a p % p)

/-- Count the sites at which every prime of a given subset hits. -/
def intersectionCount (x H : ℕ) (a : ℕ → ℕ) (T : Finset ℕ) : ℕ :=
  ((Icc 1 H).filter (fun n => T ⊆ hitSet x a n)).card

/-- The real-valued discrepancy in each signed CRT intersection is at most one. -/
theorem intersection_discrepancy {x H : ℕ} (a : ℕ → ℕ) (T : Finset ℕ)
    (inside : T ⊆ primesLE x) :
    |(intersectionCount x H a T : ℝ) - H * subsetWeight T| ≤ 1 := by
  let D := ∏ p ∈ T, p
  have positive : 0 < D := prod_pos fun p hp => (prime_of_mem_primesLE (inside hp)).pos
  have rp : 0 < (D : ℝ) := by exact_mod_cast positive
  have weight : subsetWeight T = 1 / (D : ℝ) := by simp [D, subsetWeight, one_div]
  have counts := assignment_intersection_bounds (H := H) a T inside
  have low : ((H/D : ℕ) : ℝ) ≤ (intersectionCount x H a T : ℝ) := by
    exact_mod_cast counts.1
  have high : (intersectionCount x H a T : ℝ) ≤ ((H/D : ℕ) : ℝ)+1 := by
    exact_mod_cast counts.2
  have floor : ((H/D : ℕ) : ℝ) ≤ (H : ℝ)/D := (le_div_iff₀ rp).mpr (by
    exact_mod_cast Nat.div_mul_le_self H D)
  have ceilN : H < (H/D+1)*D := by
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (H/D) D]
    have rem := Nat.mod_lt H positive
    have eq := Nat.mod_add_div H D
    omega
  have ceil : (H : ℝ)/D < ((H/D : ℕ) : ℝ)+1 :=
    (div_lt_iff₀ rp).mpr (by exact_mod_cast ceilN)
  rw [weight, mul_one_div, abs_le]
  constructor <;> linarith

/-- The finite-interval loss of a signed sieve with coefficients of absolute
value at most one is at most the cardinality of its squarefree support. -/
theorem signed_support_rounding {x H : ℕ} (a : ℕ → ℕ) (F : Finset (Finset ℕ))
    (c : Finset ℕ → ℝ) (inside : ∀ T ∈ F, T ⊆ primesLE x)
    (unit : ∀ T ∈ F, |c T| ≤ 1) :
    (H : ℝ) * (∑ T ∈ F, c T * subsetWeight T) - F.card ≤
      ∑ n ∈ Icc 1 H, ∑ T ∈ F, if T ⊆ hitSet x a n then c T else 0 := by
  classical
  have each (T : Finset ℕ) (hT : T ∈ F) :
      (H : ℝ) * (c T * subsetWeight T) - 1 ≤ c T * intersectionCount x H a T := by
    have discrepancy := intersection_discrepancy (H := H) a T (inside T hT)
    have short : |c T * ((intersectionCount x H a T : ℝ) - H * subsetWeight T)| ≤ 1 := by
      rw [abs_mul]
      simpa only [one_mul] using mul_le_mul (unit T hT) discrepancy (abs_nonneg _) zero_le_one
    have bound := (abs_le.mp short).1
    linarith only [bound]
  calc
    _ = ∑ T ∈ F, ((H : ℝ) * (c T * subsetWeight T) - 1) := by
      rw [sum_sub_distrib, ← mul_sum]
      simp
    _ ≤ ∑ T ∈ F, c T * intersectionCount x H a T := sum_le_sum each
    _ = ∑ T ∈ F, ∑ n ∈ Icc 1 H, if T ⊆ hitSet x a n then c T else 0 := by
      apply sum_congr rfl
      intro T _hT
      rw [← sum_filter]
      simp [intersectionCount, nsmul_eq_mul, mul_comm]
    _ = _ := sum_comm

/-- Any lower sieve with support products at most D and strictly positive
rounded density rules out a full canonical cover of the proposed length. -/
theorem Y_lt_of_signed_support {x H D : ℕ} (F : Finset (Finset ℕ)) (c : Finset ℕ → ℝ)
    (inside : ∀ T ∈ F, T ⊆ primesLE x) (unit : ∀ T ∈ F, |c T| ≤ 1)
    (moduli : ∀ T ∈ F, (∏ p ∈ T, p) ≤ D)
    (minorant : ∀ a n, n ∈ Icc 1 H →
      (∑ T ∈ F, if T ⊆ hitSet x a n then c T else 0) ≤
        if (hitSet x a n).Nonempty then 0 else 1)
    (positive : (D : ℝ) < (H : ℝ) * (∑ T ∈ F, c T * subsetWeight T)) :
    Erdos687.Y x < H := by
  classical
  by_contra! long
  obtain ⟨a, cover⟩ := Fleet687.Quadratic.attained x
  have hit (n : ℕ) (hn : n ∈ Icc 1 H) : (hitSet x a n).Nonempty := by
    obtain ⟨lo, hi⟩ := mem_Icc.mp hn
    obtain ⟨p, small, prime, collision⟩ := cover n (mem_Icc.mpr ⟨lo, hi.trans long⟩)
    exact ⟨p, mem_filter.mpr ⟨mem_primesLE.mpr ⟨small, prime⟩, collision⟩⟩
  have nowhere : (∑ n ∈ Icc 1 H, ∑ T ∈ F, if T ⊆ hitSet x a n then c T else 0) ≤ 0 := by
    apply sum_nonpos
    intro n hn
    simpa only [if_pos (hit n hn)] using minorant a n hn
  have count : (F.card : ℝ) ≤ D := by
    exact_mod_cast prime_support_card_le F D (fun T hT _ hp => prime_of_mem_primesLE (inside T hT hp)) moduli
  have rounded := signed_support_rounding (H := H) a F c inside unit
  linarith

end Fleet687.Bonferroni

#print axioms Fleet687.Bonferroni.intersection_discrepancy
#print axioms Fleet687.Bonferroni.signed_support_rounding
#print axioms Fleet687.Bonferroni.Y_lt_of_signed_support
