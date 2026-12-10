import lemmas.SunFullPeriodA639
import lemmas.SunShiftedSupplyA639
import lemmas.SunSharpResidualA639

/-!
# Numerical Sun windows and a pointwise obstruction consequence

Original sieve by 91c7b2. The input uses a62e's arithmetic, decoding and
window geometry, 87e9's iteration, 062e's prime semantics, and the a639
counting and aggregation results. This assembly is by sess-20261210-0037-a639.

The finite test alone cannot force a representation. A failure of the
original representation must have an ordered pair of large obstructions
at each of the distinct residuals counted here.
-/

namespace SunSuppliedWindowsA639

open SunPeelingCertificateA639 (period survivorLowerBound)
open SunShiftedSupplyA639 (Witness)

/-- The original two restricted squares followed by two free squares. -/
def Represents (n : ℕ) : Prop :=
  ∃ a b c d x y : ℕ, n = (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2 + x ^ 2 + y ^ 2

/-- The exact counting premise now holds without any sieve hypotheses. -/
theorem counted :
    SunPrimeOrderApplication062e.Counted period survivorLowerBound :=
  SunFinitePrimeResidualsA639.counted SunFullPeriodA639.restored

/-- Distinct residuals in the threefold rectangle, with no supply premise. -/
theorem triple {n t : ℕ} (ht : 1 ≤ t) (h4 : ¬ 4 ∣ n)
    (hsize : 8 * 9 ^ ((period + 1) * t) < n) :
    ∃ a c : ℕ, a ≤ 1 ∧ c ≤ 1 ∧ ∃ rs : Finset ℕ,
      rs.card = t * ((3 * t) * ((if n % 3 = 1 then 2 else 9) * survivorLowerBound)) ∧
      ∀ r ∈ rs, Witness n period t (3 * t) a c r :=
  SunShiftedSupplyA639.triple_set (n := n) (t := t) counted ht (by decide)
    (fun e => h4 (Nat.dvd_of_mod_eq_zero e)) hsize

/-- Distinct residuals in the wide rectangle, with the full trimming term. -/
theorem wide {n t : ℕ} (ht : 1 ≤ t) (h4 : ¬ 4 ∣ n)
    (hsize : 8 * 9 ^ ((period + 1) * t) < n) :
    ∃ a c : ℕ, a ≤ 1 ∧ c ≤ 1 ∧ ∃ rs : Finset ℕ,
      rs.card = (16 * (((period + 1) * t) / 211)) *
        ((if n % 3 = 1 then 2 else 9) * (t * survivorLowerBound - (676 - t))) ∧
      ∀ r ∈ rs, Witness n period t (16 * (((period + 1) * t) / 211)) a c r :=
  SunShiftedSupplyA639.wide_set (n := n) (t := t) counted ht
    (show period ≤ SunWideColumnsA62e.cap from Nat.le_refl _)
    (fun e => h4 (Nat.dvd_of_mod_eq_zero e)) hsize

private theorem weighted_square (p a b : ℕ) :
    (2 ^ a * p ^ b) ^ 2 = 4 ^ a * (p ^ 2) ^ b := by
  have flip (x k : ℕ) : (x ^ k) ^ 2 = (x ^ 2) ^ k := by
    rw [← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm k 2]
  exact (Nat.mul_pow _ _ _).trans (congrArg₂ Nat.mul (flip 2 a) (flip p b))

private theorem norm_gives_representation {n M t J a c r : ℕ}
    (w : Witness n M t J a c r) (hnorm : SunPrimitiveObstructions.Norm r) :
    Represents n := by
  obtain ⟨_, _, _, _, b, d, _, _, _, eq⟩ := w
  obtain ⟨x, y, hxy⟩ := hnorm
  refine ⟨a, b, c, d, x, y, ?_⟩
  rw [weighted_square, weighted_square, Nat.add_assoc _ (x ^ 2) (y ^ 2), ← hxy,
    Nat.add_comm _ r, ← Nat.add_assoc]
  exact eq

/-- A counterexample forces two large odd inert valuations at every member
of the same explicit finite set. The obstructing primes may repeat across
different members. -/
theorem many_obstructions {n t : ℕ} (ht : 1 ≤ t) (h4 : ¬ 4 ∣ n)
    (hsize : 8 * 9 ^ ((period + 1) * t) < n) (bad : ¬ Represents n) :
    ∃ a c : ℕ, a ≤ 1 ∧ c ≤ 1 ∧ ∃ rs : Finset ℕ,
      rs.card = (16 * (((period + 1) * t) / 211)) *
        ((if n % 3 = 1 then 2 else 9) * (t * survivorLowerBound - (676 - t))) ∧
      ∀ r ∈ rs, Witness n period t (16 * (((period + 1) * t) / 211)) a c r ∧
        86434013 ≤ r ∧ ∃ p q : ℕ, 9283 ≤ p ∧ p < q ∧ 9311 ≤ q ∧
          SunPrimitiveObstructions.Obstructs p r ∧
          SunPrimitiveObstructions.Obstructs q r ∧ p * q ∣ r := by
  obtain ⟨a, c, ha, hc, rs, card, good⟩ := wide ht h4 hsize
  refine ⟨a, c, ha, hc, rs, card, ?_⟩
  intro r hr
  have w := good r hr
  have screen : SunSharpResidualA639.Screened r :=
    ⟨w.1, w.2.1, w.2.2.1, w.2.2.2.1⟩
  have noNorm : ¬ SunPrimitiveObstructions.Norm r := fun hn => bad (norm_gives_representation w hn)
  have bound : 86434013 ≤ r := Nat.le_of_not_gt
    (fun low => noNorm (SunSharpResidualA639.norm_below screen low))
  exact ⟨w, bound, SunSharpResidualA639.large_pair screen noNorm⟩

end SunSuppliedWindowsA639
