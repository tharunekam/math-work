module

public import Mathlib.NumberTheory.Divisors
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith

/-!
# Divisor packing across an endpoint-dependent window

Distinct large divisors whose residues place a multiple in the last K
predecessors each contribute two incidences. The square bound separates the
selected divisors from their complements; the residue fibers prevent counting
a selected divisor at more than one shift. No bound on a fixed divisor library
or assertion of uniform existence of these certificates is made here.
-/

@[expose] public section

namespace Erdos647DivisorPacking

open Finset

/-- An arbitrary finite set of divisors below a common strict square-root
cutoff supplies that many distinct complementary divisors as well. -/
theorem twice_card_small_divisor_set_le {m B : ℕ} (D : Finset ℕ)
    (hlarge : B * B < m)
    (hD : ∀ d ∈ D, 0 < d ∧ d ∣ m ∧ d ≤ B) :
    2 * D.card ≤ m.divisors.card := by
  have hm : m ≠ 0 := by omega
  let E := D.image fun d => m / d
  have hdisjoint : Disjoint D E := by
    rw [disjoint_left]
    intro x hx hE
    obtain ⟨y, hy, hyeq⟩ := mem_image.mp hE
    have hproduct := Nat.mul_div_cancel' (hD y hy).2.1
    rw [hyeq] at hproduct
    have hbound := Nat.mul_le_mul (hD y hy).2.2 (hD x hx).2.2
    omega
  have hinj : Set.InjOn (fun d => m / d) D := by
    intro x hx y hy hxy
    have h := congrArg (fun z => m / z) hxy
    rw [Nat.div_div_self (hD x hx).2.1 hm,
      Nat.div_div_self (hD y hy).2.1 hm] at h
    exact h
  have hEcard : E.card = D.card := card_image_of_injOn hinj
  have hsubset : D ∪ E ⊆ m.divisors := by
    intro x hx
    rcases mem_union.mp hx with hx | hx
    · exact Nat.mem_divisors.mpr ⟨(hD x hx).2.1, hm⟩
    · obtain ⟨d, hd, rfl⟩ := mem_image.mp hx
      exact Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (hD d hd).2.1, hm⟩
  have hcard := card_le_card hsubset
  rw [card_union_of_disjoint hdisjoint, hEcard] at hcard
  omega

/-- A set of endpoint-dependent divisors, each larger than the window, packs
two actual divisor incidences per element into the last K predecessors. -/
theorem twice_card_residue_pack_le_mass (n K B : ℕ) (D : Finset ℕ)
    (hKn : K < n) (hlarge : B * B < n - K)
    (hD : ∀ d ∈ D, K < d ∧ d ≤ B ∧ 0 < n % d ∧ n % d ≤ K) :
    2 * D.card ≤ ∑ i ∈ range K, (n - (i + 1)).divisors.card := by
  let F := fun i => D.filter fun d => n % d - 1 = i
  have hfilter : (D.filter fun d => n % d - 1 ∈ range K) = D := by
    apply filter_eq_self.mpr
    intro d hd
    have h := hD d hd
    exact mem_range.mpr (by omega)
  have hpartition : (∑ i ∈ range K, (F i).card) = D.card := by
    have h := sum_card_fiberwise_eq_card_filter D (range K) (fun d => n % d - 1)
    rw [hfilter] at h
    exact h
  have hper (i : ℕ) (hi : i ∈ range K) :
      2 * (F i).card ≤ (n - (i + 1)).divisors.card := by
    have hiK := mem_range.mp hi
    apply twice_card_small_divisor_set_le (F i) (B := B) (by omega)
    intro d hd
    obtain ⟨hdD, hdi⟩ := mem_filter.mp hd
    have hdall := hD d hdD
    have hresidue : n % d = i + 1 := by omega
    refine ⟨by omega, ?_, hdall.2.1⟩
    rw [← hresidue]
    exact Nat.dvd_sub_mod n
  have hsum := sum_le_sum hper
  rw [← mul_sum, hpartition] at hsum
  exact hsum

/-- A purely integer residue-packing certificate yields a strict actual
divisor-mass excess. This is sufficient; its converse is not asserted. -/
theorem mass_excess_of_residue_pack (n K B : ℕ) (D : Finset ℕ)
    (hKn : K < n) (hlarge : B * B < n - K)
    (hD : ∀ d ∈ D, K < d ∧ d ≤ B ∧ 0 < n % d ∧ n % d ≤ K)
    (hcount : K * (K + 5) < 4 * D.card) :
    K * (K + 5) < 2 * (∑ i ∈ range K, (n - (i + 1)).divisors.card) := by
  have h := twice_card_residue_pack_le_mass n K B D hKn hlarge hD
  omega

/-- Exact strengthened packing: arbitrary sets of actual divisors at most K
can be supplied independently at each shift. They are disjoint from the
selected residue pack, whose elements exceed K. All their complementary
divisors are counted as well. -/
theorem twice_card_residue_pack_add_baseline_le_mass
    (n K B : ℕ) (D : Finset ℕ) (A : ℕ → Finset ℕ)
    (hKn : K < n) (hKB : K ≤ B) (hlarge : B * B < n - K)
    (hD : ∀ d ∈ D, K < d ∧ d ≤ B ∧ 0 < n % d ∧ n % d ≤ K)
    (hA : ∀ i ∈ range K, ∀ a ∈ A i, 0 < a ∧ a ≤ K ∧ a ∣ n - (i + 1)) :
    2 * (D.card + ∑ i ∈ range K, (A i).card) ≤
      ∑ i ∈ range K, (n - (i + 1)).divisors.card := by
  let F := fun i => D.filter fun d => n % d - 1 = i
  have hfilter : (D.filter fun d => n % d - 1 ∈ range K) = D := by
    apply filter_eq_self.mpr
    intro d hd
    have h := hD d hd
    exact mem_range.mpr (by omega)
  have hpartition : (∑ i ∈ range K, (F i).card) = D.card := by
    have h := sum_card_fiberwise_eq_card_filter D (range K) (fun d => n % d - 1)
    rw [hfilter] at h
    exact h
  have hper (i : ℕ) (hi : i ∈ range K) :
      2 * ((A i).card + (F i).card) ≤ (n - (i + 1)).divisors.card := by
    have hiK := mem_range.mp hi
    have hdisjoint : Disjoint (A i) (F i) := by
      rw [disjoint_left]
      intro a ha hf
      have hasmall := hA i hi a ha
      have halarge := hD a (mem_filter.mp hf).1
      omega
    have hpair := twice_card_small_divisor_set_le (A i ∪ F i)
      (B := B) (m := n - (i + 1)) (by omega) (by
        intro a ha
        rcases mem_union.mp ha with ha | ha
        · have h := hA i hi a ha
          exact ⟨h.1, h.2.2, h.2.1.trans hKB⟩
        · obtain ⟨haD, hai⟩ := mem_filter.mp ha
          have hall := hD a haD
          have hresidue : n % a = i + 1 := by omega
          refine ⟨by omega, ?_, hall.2.1⟩
          rw [← hresidue]
          exact Nat.dvd_sub_mod n)
    simpa only [card_union_of_disjoint hdisjoint] using hpair
  have hsum := sum_le_sum hper
  rw [← mul_sum, sum_add_distrib, hpartition] at hsum
  omega

/-- The full available baseline of divisors at most K at one shift. -/
def smallDivisors (n K i : ℕ) : Finset ℕ :=
  (Icc 1 K).filter fun d => d ∣ n - (i + 1)

/-- The useful strengthened lower bound with every actual small divisor
included, so the universal pair and all other available small pairs remain. -/
theorem twice_card_residue_pack_add_small_divisors_le_mass
    (n K B : ℕ) (D : Finset ℕ)
    (hKn : K < n) (hKB : K ≤ B) (hlarge : B * B < n - K)
    (hD : ∀ d ∈ D, K < d ∧ d ≤ B ∧ 0 < n % d ∧ n % d ≤ K) :
    2 * (D.card + ∑ i ∈ range K, (smallDivisors n K i).card) ≤
      ∑ i ∈ range K, (n - (i + 1)).divisors.card := by
  apply twice_card_residue_pack_add_baseline_le_mass n K B D
    (smallDivisors n K) hKn hKB hlarge hD
  intro i hi a ha
  obtain ⟨haK, hadvd⟩ := mem_filter.mp ha
  obtain ⟨ha1, haK⟩ := mem_Icc.mp haK
  exact ⟨ha1, haK, hadvd⟩

/-- Sufficient mass-excess condition with the complete small-divisor baseline.
Its uniform availability at all large endpoints is still an unproved goal. -/
theorem mass_excess_of_residue_pack_with_small_divisors
    (n K B : ℕ) (D : Finset ℕ)
    (hKn : K < n) (hKB : K ≤ B) (hlarge : B * B < n - K)
    (hD : ∀ d ∈ D, K < d ∧ d ≤ B ∧ 0 < n % d ∧ n % d ≤ K)
    (hcount : K * (K + 5) <
      4 * (D.card + ∑ i ∈ range K, (smallDivisors n K i).card)) :
    K * (K + 5) < 2 * (∑ i ∈ range K, (n - (i + 1)).divisors.card) := by
  have h := twice_card_residue_pack_add_small_divisors_le_mass n K B D
    hKn hKB hlarge hD
  omega

end Erdos647DivisorPacking

#print axioms Erdos647DivisorPacking.twice_card_small_divisor_set_le
#print axioms Erdos647DivisorPacking.twice_card_residue_pack_le_mass
#print axioms Erdos647DivisorPacking.mass_excess_of_residue_pack
#print axioms Erdos647DivisorPacking.twice_card_residue_pack_add_baseline_le_mass
#print axioms Erdos647DivisorPacking.twice_card_residue_pack_add_small_divisors_le_mass
#print axioms Erdos647DivisorPacking.mass_excess_of_residue_pack_with_small_divisors
