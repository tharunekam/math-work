module

public import Mathlib.NumberTheory.Divisors
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith

/-!
# Exact common-cutoff divisor mass in a thin window

Below a common strict square-root cutoff, complementary divisor pairs account
for the full window mass except for at most one central square divisor. This
is an unconditional comparison of two existing quantities, not a uniform
lower bound for either quantity and not an Erdos647 root proof.
-/

@[expose] public section

namespace Erdos647CommonCutoff

open Finset

/-- Actual divisors at most the fixed cutoff. -/
def cutoffDivisors (m B : ℕ) : Finset ℕ :=
  m.divisors.filter fun d => d ≤ B

/-- Two integer factors above B in this thin strip must both equal B+1. -/
theorem central_factors_eq {B a b : ℕ}
    (ha : B < a) (hb : B < b)
    (hab : a * b < (B + 1) * (B + 2)) :
    a = B + 1 ∧ b = B + 1 := by
  have ha1 : B + 1 ≤ a := by omega
  have hb1 : B + 1 ≤ b := by omega
  constructor
  · by_contra h
    have ha2 : B + 2 ≤ a := by omega
    have hmul := Nat.mul_le_mul ha2 hb1
    nlinarith
  · by_contra h
    have hb2 : B + 2 ≤ b := by omega
    have hmul := Nat.mul_le_mul ha1 hb2
    omega

/-- In the thin strip, the only divisor not paired from the cutoff side is
the single central divisor B+1 of the square (B+1)^2. -/
theorem divisors_card_eq_twice_cutoff_add_square {m B : ℕ}
    (hlow : B * B < m) (hhigh : m < (B + 1) * (B + 2)) :
    m.divisors.card = 2 * (cutoffDivisors m B).card +
      if m = (B + 1) * (B + 1) then 1 else 0 := by
  have hm : m ≠ 0 := by omega
  let S := cutoffDivisors m B
  let E := S.image fun d => m / d
  let P := S ∪ E
  have hS (d : ℕ) (hd : d ∈ S) : d ∣ m ∧ d ≤ B := by
    obtain ⟨hdiv, hbound⟩ := mem_filter.mp hd
    exact ⟨(Nat.mem_divisors.mp hdiv).1, hbound⟩
  have hdisjoint : Disjoint S E := by
    rw [disjoint_left]
    intro x hx hE
    obtain ⟨y, hy, hyeq⟩ := mem_image.mp hE
    have hproduct := Nat.mul_div_cancel' (hS y hy).1
    rw [hyeq] at hproduct
    have hbound := Nat.mul_le_mul (hS y hy).2 (hS x hx).2
    omega
  have hinj : Set.InjOn (fun d => m / d) S := by
    intro x hx y hy hxy
    have h := congrArg (fun z => m / z) hxy
    rw [Nat.div_div_self (hS x hx).1 hm,
      Nat.div_div_self (hS y hy).1 hm] at h
    exact h
  have hEcard : E.card = S.card := card_image_of_injOn hinj
  have hPcard : P.card = 2 * S.card := by
    dsimp [P]
    rw [card_union_of_disjoint hdisjoint, hEcard]
    omega
  have hPsubset : P ⊆ m.divisors := by
    intro d hd
    rcases mem_union.mp hd with hd | hd
    · exact (mem_filter.mp hd).1
    · obtain ⟨x, hx, rfl⟩ := mem_image.mp hd
      exact Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (hS x hx).1, hm⟩
  have hexhaust (d : ℕ) (hd : d ∈ m.divisors) :
      d ∈ P ∨ (m = (B + 1) * (B + 1) ∧ d = B + 1) := by
    have hdm : d ∣ m := (Nat.mem_divisors.mp hd).1
    by_cases hsmall : d ≤ B
    · exact Or.inl (mem_union_left _ (mem_filter.mpr ⟨hd, hsmall⟩))
    by_cases hcomplement : m / d ≤ B
    · apply Or.inl
      apply mem_union_right
      apply mem_image.mpr
      refine ⟨m / d, ?_, Nat.div_div_self hdm hm⟩
      exact mem_filter.mpr
        ⟨Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hdm, hm⟩, hcomplement⟩
    have hproduct : d * (m / d) = m := Nat.mul_div_cancel' hdm
    have hcentral := central_factors_eq (by omega : B < d)
      (by omega : B < m / d) (by simpa only [hproduct] using hhigh)
    have hcentral_product : d * (m / d) = (B + 1) * (B + 1) :=
      congrArg₂ (fun x y : ℕ => x * y) hcentral.1 hcentral.2
    exact Or.inr ⟨hproduct.symm.trans hcentral_product, hcentral.1⟩
  by_cases hsquare : m = (B + 1) * (B + 1)
  · have hcenter : B + 1 ∈ m.divisors := by
      apply Nat.mem_divisors.mpr
      refine ⟨?_, hm⟩
      rw [hsquare]
      exact dvd_mul_right _ _
    have hcenter_not : B + 1 ∉ P := by
      intro h
      rcases mem_union.mp h with h | h
      · have := (hS (B + 1) h).2
        omega
      · obtain ⟨d, hd, heq⟩ := mem_image.mp h
        have hproduct := Nat.mul_div_cancel' (hS d hd).1
        rw [heq, hsquare] at hproduct
        have hbound := (hS d hd).2
        nlinarith
    have heq : m.divisors = insert (B + 1) P := by
      ext d
      constructor
      · intro hd
        rcases hexhaust d hd with h | h
        · exact mem_insert_of_mem h
        · exact mem_insert.mpr (Or.inl h.2)
      · intro hd
        rcases mem_insert.mp hd with rfl | hd
        · exact hcenter
        · exact hPsubset hd
    rw [heq, card_insert_of_notMem hcenter_not, hPcard, if_pos hsquare]
  · have heq : m.divisors = P := by
      apply Subset.antisymm
      · intro d hd
        rcases hexhaust d hd with h | h
        · exact h
        · exact (hsquare h.1).elim
      · exact hPsubset
    rw [heq, hPcard, if_neg hsquare, Nat.add_zero]

/-- The actual divisor mass in the K predecessors. -/
def prefixMass (n K : ℕ) : ℕ :=
  ∑ i ∈ range K, (n - (i + 1)).divisors.card

/-- The mass counted using only divisors at most the common cutoff B. -/
def cutoffMass (n K B : ℕ) : ℕ :=
  ∑ i ∈ range K, (cutoffDivisors (n - (i + 1)) B).card

/-- Shifts at which the one possible central square occurs. -/
def squareShifts (n K B : ℕ) : Finset ℕ :=
  (range K).filter fun i => n - (i + 1) = (B + 1) * (B + 1)

/-- Exact common-cutoff comparison, retaining the possible square correction. -/
theorem prefix_mass_eq_twice_cutoff_add_square_shifts {n K B : ℕ}
    (hlow : B * B < n - K) (hhigh : n - K ≤ (B + 1) * (B + 1))
    (hKB : K ≤ B) :
    prefixMass n K = 2 * cutoffMass n K B + (squareShifts n K B).card := by
  have hKn : K < n := by omega
  have hterm (i : ℕ) (hi : i ∈ range K) :
      (n - (i + 1)).divisors.card =
        2 * (cutoffDivisors (n - (i + 1)) B).card +
          if n - (i + 1) = (B + 1) * (B + 1) then 1 else 0 := by
    have hiK := mem_range.mp hi
    apply divisors_card_eq_twice_cutoff_add_square (by omega)
    have hlt : n - (i + 1) < n := by omega
    have hn : n ≤ (B + 1) * (B + 1) + K := by omega
    nlinarith
  unfold prefixMass cutoffMass squareShifts
  rw [sum_congr rfl hterm, sum_add_distrib, ← mul_sum]
  simp

/-- The central square occurs at at most one shift of a positive window. -/
theorem square_shifts_card_le_one {n K B : ℕ} (hKn : K < n) :
    (squareShifts n K B).card ≤ 1 := by
  apply card_le_one.mpr
  intro i hi j hj
  obtain ⟨hiK, hieq⟩ := mem_filter.mp hi
  obtain ⟨hjK, hjeq⟩ := mem_filter.mp hj
  have hiKn := mem_range.mp hiK
  have hjKn := mem_range.mp hjK
  omega

/-- Under the upper endpoint condition the central square occurs exactly
when it is strictly below n. Equality at the lower endpoint is included. -/
theorem square_shifts_card_eq_indicator {n K B : ℕ}
    (hKn : K < n) (hhigh : n - K ≤ (B + 1) * (B + 1)) :
    (squareShifts n K B).card =
      if (B + 1) * (B + 1) < n then 1 else 0 := by
  by_cases hsquare : (B + 1) * (B + 1) < n
  · let j := n - (B + 1) * (B + 1) - 1
    have hj : j < K := by dsimp [j]; omega
    have hjeq : n - (j + 1) = (B + 1) * (B + 1) := by dsimp [j]; omega
    have hset : squareShifts n K B = {j} := by
      ext i
      simp only [squareShifts, mem_filter, mem_range, mem_singleton]
      constructor
      · rintro ⟨hi, heq⟩
        dsimp [j]
        omega
      · intro heq
        subst i
        exact ⟨hj, hjeq⟩
    rw [hset, card_singleton, if_pos hsquare]
  · have hempty : squareShifts n K B = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro i hi
      obtain ⟨hiK, heq⟩ := mem_filter.mp hi
      have hiKn := mem_range.mp hiK
      omega
    rw [hempty, card_empty, if_neg hsquare]

/-- Exact scalar correction to the doubled common-cutoff mass. -/
theorem prefix_mass_eq_twice_cutoff_add_indicator {n K B : ℕ}
    (hlow : B * B < n - K) (hhigh : n - K ≤ (B + 1) * (B + 1))
    (hKB : K ≤ B) :
    prefixMass n K = 2 * cutoffMass n K B +
      if (B + 1) * (B + 1) < n then 1 else 0 := by
  rw [prefix_mass_eq_twice_cutoff_add_square_shifts hlow hhigh hKB,
    square_shifts_card_eq_indicator (by omega : K < n) hhigh]

/-- The common-cutoff pairing loses at most one divisor over the entire window. -/
theorem prefix_mass_cutoff_error_le_one {n K B : ℕ}
    (hlow : B * B < n - K) (hhigh : n - K ≤ (B + 1) * (B + 1))
    (hKB : K ≤ B) :
    2 * cutoffMass n K B ≤ prefixMass n K ∧
      prefixMass n K ≤ 2 * cutoffMass n K B + 1 := by
  have heq := prefix_mass_eq_twice_cutoff_add_square_shifts hlow hhigh hKB
  have hcard := square_shifts_card_le_one (B := B) (by omega : K < n)
  omega

end Erdos647CommonCutoff

#print axioms Erdos647CommonCutoff.central_factors_eq
#print axioms Erdos647CommonCutoff.divisors_card_eq_twice_cutoff_add_square
#print axioms Erdos647CommonCutoff.prefix_mass_eq_twice_cutoff_add_square_shifts
#print axioms Erdos647CommonCutoff.square_shifts_card_le_one
#print axioms Erdos647CommonCutoff.square_shifts_card_eq_indicator
#print axioms Erdos647CommonCutoff.prefix_mass_eq_twice_cutoff_add_indicator
#print axioms Erdos647CommonCutoff.prefix_mass_cutoff_error_le_one
