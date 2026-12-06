import Bonferroni
import Mathlib

/-! Simultaneous prime residue classes and uniform integer bounds for their intersection counts. -/

namespace Fleet687.Bonferroni

open Finset Nat

/-- Binomial hit moments can be summed over intersections of distinct classes. -/
theorem moment_eq_intersections {α ι : Type*} [DecidableEq ι]
    (domain : Finset α) (classes : Finset ι) (incidence : α → Finset ι)
    (inside : ∀ n ∈ domain, incidence n ⊆ classes) (j : ℕ) :
    moment domain (fun n => (incidence n).card) j =
      ∑ T ∈ classes.powersetCard j, ((domain.filter (fun n => T ⊆ incidence n)).card : ℤ) := by
  classical
  have row (n : α) (hn : n ∈ domain) :
      (classes.powersetCard j).filter (fun T => T ⊆ incidence n) = (incidence n).powersetCard j := by
    ext T
    simp only [mem_filter, mem_powersetCard]
    exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨h.1.trans (inside n hn), h.2⟩, h.1⟩⟩
  unfold moment
  calc
    _ = ∑ n ∈ domain, ∑ T ∈ classes.powersetCard j,
        if T ⊆ incidence n then (1 : ℤ) else 0 := by
      apply sum_congr rfl
      intro n hn
      rw [← Finset.sum_filter, row n hn]
      simp
    _ = ∑ T ∈ classes.powersetCard j, ∑ n ∈ domain,
        if T ⊆ incidence n then (1 : ℤ) else 0 := Finset.sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro T _hT
      rw [← Finset.sum_filter]
      simp

/-- A simultaneous assignment at finitely many distinct primes specifies
exactly one congruence class modulo their product, including the empty product. -/
theorem intersection_is_class (T : Finset ℕ) (prime : ∀ p ∈ T, p.Prime) (a : ℕ → ℕ) :
    ∃ b : ℕ, ∀ n : ℕ, (∀ p ∈ T, n ≡ a p [MOD p]) ↔ n ≡ b [MOD ∏ p ∈ T, p] := by
  classical
  have nz : ∀ p ∈ T, (fun q : ℕ => q) p ≠ 0 := fun p hp => (prime p hp).ne_zero
  have cop : Set.Pairwise (T : Set ℕ) (Function.onFun Nat.Coprime fun q : ℕ => q) :=
    fun p hp q hq ne => (Nat.coprime_primes (prime p hp) (prime q hq)).mpr ne
  obtain ⟨b, hb⟩ := Nat.chineseRemainderOfFinset a (fun q : ℕ => q) T nz cop
  have merge {u v : ℕ} (order : u ≤ v) (each : ∀ p ∈ T, u ≡ v [MOD p]) :
      u ≡ v [MOD ∏ p ∈ T, p] := by
    apply (Nat.modEq_iff_dvd' order).mpr
    exact Finset.prod_primes_dvd (v-u) (fun p hp => (prime p hp).prime) (fun p hp => (each p hp).dvd')
  refine ⟨b, fun n => ⟨?_, ?_⟩⟩
  · intro assignment
    have same (p : ℕ) (hp : p ∈ T) := (assignment p hp).trans (hb p hp).symm
    rcases le_total n b with order | order
    · exact merge order same
    · exact (merge order (fun p hp => (same p hp).symm)).symm
  · intro h p hp
    exact (h.of_dvd (Finset.dvd_prod_of_mem (fun q : ℕ => q) hp)).trans (hb p hp)

/-- The number of representatives of any one residue in [1,H] differs from
the integer quotient H / d by at most one, uniformly over the chosen class. -/
theorem class_count_bounds (H b d : ℕ) (positive : 0 < d) :
    let T := (Icc 1 H).filter (fun n => n ≡ b [MOD d])
    H / d ≤ T.card ∧ T.card ≤ H / d + 1 := by
  classical
  let T := (Icc 1 H).filter (fun n => n ≡ b [MOD d])
  let first := if b % d = 0 then d else b % d
  have low : 0 < first := by
    dsimp only [first]
    split <;> omega
  have high : first ≤ d := by
    dsimp only [first]
    split
    · exact le_rfl
    · exact (Nat.mod_lt b positive).le
  have first_class : first ≡ b [MOD d] := by
    by_cases zero : b % d = 0
    · change (if b % d = 0 then d else b % d) % d = b % d
      rw [if_pos zero, Nat.mod_self, zero]
    · simpa only [first, if_neg zero] using Nat.mod_modEq b d
  let place (i : Fin (H / d)) : T :=
    ⟨i.val * d + first, mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by
      calc
        i.val * d + first ≤ i.val * d + d := Nat.add_le_add_left high _
        _ = (i.val + 1) * d := by ring
        _ ≤ H := (Nat.le_div_iff_mul_le positive).mp i.isLt⟩, by
      have z : i.val * d ≡ 0 [MOD d] := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_left d i.val)
      exact ((show i.val*d+first ≡ first [MOD d] by simpa only [zero_add] using z.add_right first)).trans first_class⟩⟩
  have distinct : Function.Injective place := by
    intro i j same
    apply Fin.ext
    have eq : i.val * d + first = j.val * d + first := congrArg Subtype.val same
    exact mul_right_cancel₀ positive.ne' (Nat.add_right_cancel eq)
  let slot (n : T) : Fin (H / d + 1) :=
    ⟨n.val / d, Nat.lt_succ_of_le (Nat.div_le_div_right (mem_Icc.mp (mem_filter.mp n.property).1).2)⟩
  have unique : Function.Injective slot := by
    intro u v same
    have q : u.val / d = v.val / d := congrArg Fin.val same
    have rem : u.val % d = v.val % d := (mem_filter.mp u.property).2.trans (mem_filter.mp v.property).2.symm
    apply Subtype.ext
    calc
      u.val = u.val % d + d * (u.val / d) := (Nat.mod_add_div _ _).symm
      _ = v.val % d + d * (v.val / d) := by rw [rem, q]
      _ = v.val := Nat.mod_add_div _ _
  exact ⟨by simpa only [Fintype.card_fin, Fintype.card_coe] using Fintype.card_le_of_injective place distinct,
    by simpa only [Fintype.card_fin, Fintype.card_coe] using Fintype.card_le_of_injective slot unique⟩

/-- Uniform bounds for the actual intersections arising from one canonical assignment. -/
theorem assignment_intersection_bounds {x H : ℕ} (a : ℕ → ℕ) (T : Finset ℕ)
    (subset : T ⊆ primesLE x) :
    let D := ∏ p ∈ T, p
    let S := (Icc 1 H).filter (fun n => T ⊆ (primesLE x).filter (fun p => n % p = a p % p))
    H / D ≤ S.card ∧ S.card ≤ H / D + 1 := by
  classical
  have hp (p : ℕ) (h : p ∈ T) : p.Prime := prime_of_mem_primesLE (subset h)
  obtain ⟨b, congruent⟩ := intersection_is_class T hp a
  have eq : (Icc 1 H).filter (fun n => T ⊆ (primesLE x).filter (fun p => n % p = a p % p)) =
      (Icc 1 H).filter (fun n => n ≡ b [MOD ∏ p ∈ T, p]) := by
    ext n
    simp only [mem_filter]
    constructor
    · intro h
      exact ⟨h.1, (congruent n).mp (fun p member => (mem_filter.mp (h.2 member)).2)⟩
    · intro h
      exact ⟨h.1, fun p member => mem_filter.mpr ⟨subset member, (congruent n).mpr h.2 p member⟩⟩
  dsimp only
  rw [eq]
  exact class_count_bounds H b _ (Finset.prod_pos fun p member => (hp p member).pos)

/-- Integer count in a complete block for each j-prime intersection. -/
def lowerMoment (x H j : ℕ) : ℤ :=
  ∑ T ∈ (primesLE x).powersetCard j, ((H / (∏ p ∈ T, p) : ℕ) : ℤ)

/-- Rounding a single incomplete block costs at most one for each intersection. -/
def upperMoment (x H j : ℕ) : ℤ :=
  ∑ T ∈ (primesLE x).powersetCard j, (((H / (∏ p ∈ T, p) : ℕ) : ℤ) + 1)

theorem moment_bounds (x H j : ℕ) (a : ℕ → ℕ) :
    lowerMoment x H j ≤ moment (Icc 1 H) (hits x a) j ∧
    moment (Icc 1 H) (hits x a) j ≤ upperMoment x H j := by
  classical
  let inc (n : ℕ) := (primesLE x).filter (fun p => n % p = a p % p)
  have inside (n : ℕ) (_hn : n ∈ Icc 1 H) : inc n ⊆ primesLE x := filter_subset _ _
  have joined := moment_eq_intersections (Icc 1 H) (primesLE x) inc inside j
  change lowerMoment x H j ≤ moment (Icc 1 H) (fun n => (inc n).card) j ∧
    moment (Icc 1 H) (fun n => (inc n).card) j ≤ upperMoment x H j
  rw [joined]
  constructor
  · apply Finset.sum_le_sum
    intro T hT
    exact_mod_cast (assignment_intersection_bounds (H := H) a T (mem_powersetCard.mp hT).1).1
  · apply Finset.sum_le_sum
    intro T hT
    exact_mod_cast (assignment_intersection_bounds (H := H) a T (mem_powersetCard.mp hT).1).2

/-- A residue-assignment-independent, finite-integer certificate for canonical Y. -/
theorem Y_lt_of_prime_products {x H k : ℕ}
    (positive : 0 < ∑ j ∈ range (2*k+2),
      if Even j then lowerMoment x H j else -upperMoment x H j) :
    Erdos687.Y x < H := by
  apply Y_lt_of_positive_truncation (k := k)
  intro a
  apply positive.trans_le
  apply Finset.sum_le_sum
  intro j _hj
  rcases Nat.even_or_odd j with h | h
  · rw [if_pos h, h.neg_one_pow, one_mul]
    exact (moment_bounds x H j a).1
  · rw [if_neg (Nat.not_even_iff_odd.mpr h), h.neg_one_pow, neg_one_mul]
    exact neg_le_neg (moment_bounds x H j a).2

end Fleet687.Bonferroni

#print axioms Fleet687.Bonferroni.moment_eq_intersections
#print axioms Fleet687.Bonferroni.intersection_is_class
#print axioms Fleet687.Bonferroni.class_count_bounds

#print axioms Fleet687.Bonferroni.assignment_intersection_bounds
#print axioms Fleet687.Bonferroni.moment_bounds
#print axioms Fleet687.Bonferroni.Y_lt_of_prime_products
