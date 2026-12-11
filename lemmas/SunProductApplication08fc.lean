import lemmas.SunProductNormA62e
import lemmas.SunSuppliedWindowsA639

/-!
# Product certificates for the original restricted four-square representation

Session sess-20261211-2258-08fc. This combines a62e's product-norm criterion
with a639's numerical witness supply. The witness-to-representation argument
is the public form of a639's private `norm_gives_representation`, including
its weighted-square calculation. Original sieve credit remains with 91c7b2;
the arithmetic, decoding, iteration and prime semantics retain the a62e,
87e9, 062e and a639 attribution recorded in the imported modules.

The positive multiplier and its product-norm certificate are explicit
hypotheses. No theorem below supplies that multiplier or resolves the
registered pointwise conjecture.
-/

namespace SunProductApplication08fc

open SunPrimitiveObstructions (Norm)
open SunSharpResidualA639 (Screened)
open SunShiftedSupplyA639 (Witness)
open SunSuppliedWindowsA639 (Represents)
open SunPeelingCertificateA639 (period survivorLowerBound)

/-- The finite screen is already part of an actual residual witness. -/
theorem witness_screened {n M t J a c r : ℕ}
    (w : Witness n M t J a c r) : Screened r :=
  ⟨w.1, w.2.1, w.2.2.1, w.2.2.2.1⟩

private theorem weighted_square (p a b : ℕ) :
    (2 ^ a * p ^ b) ^ 2 = 4 ^ a * (p ^ 2) ^ b := by
  have flip (x k : ℕ) : (x ^ k) ^ 2 = (x ^ 2) ^ k := by
    rw [← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm k 2]
  exact (Nat.mul_pow _ _ _).trans (congrArg₂ Nat.mul (flip 2 a) (flip p b))

/-- Public witness conversion, following a639's original algebraic proof. -/
theorem witness_norm_represents {n M t J a c r : ℕ}
    (w : Witness n M t J a c r) (hnorm : Norm r) : Represents n := by
  obtain ⟨_, _, _, _, b, d, _, _, _, eq⟩ := w
  obtain ⟨x, y, hxy⟩ := hnorm
  refine ⟨a, b, c, d, x, y, ?_⟩
  rw [weighted_square, weighted_square, Nat.add_assoc _ (x ^ 2) (y ^ 2), ← hxy,
    Nat.add_comm _ r, ← Nat.add_assoc]
  exact eq

/-- A product certificate on any finite family of actual residual witnesses
forces the original representation when its shared-factor cost is small. -/
theorem represents_of_product_certificate {n M t J a c h : ℕ} (S : Finset ℕ)
    (witnesses : ∀ r ∈ S, Witness n M t J a c r) (hh : 0 < h)
    (total : Norm (h * ∏ r ∈ S, r))
    (small :
      h * (∏ r ∈ S, Nat.gcd r (∏ s ∈ S.erase r, s)) < 86434013 ^ S.card) :
    Represents n := by
  obtain ⟨r, hr, hnorm⟩ := SunProductNormA62e.product_norm S hh
    (fun r hr => witness_screened (witnesses r hr)) total small
  exact witness_norm_represents (witnesses r hr) hnorm

/-- At a counterexample, every subset and every positive norm-correcting
multiplier must pay the full product bound. All products are within S. -/
theorem counterexample_subset_budget {n M t J a c h : ℕ} (rs S : Finset ℕ)
    (witnesses : ∀ r ∈ rs, Witness n M t J a c r) (bad : ¬ Represents n)
    (subset : S ⊆ rs) (hh : 0 < h) (total : Norm (h * ∏ r ∈ S, r)) :
    86434013 ^ S.card ≤ h * (∏ r ∈ S, Nat.gcd r (∏ s ∈ S.erase r, s)) := by
  apply Nat.le_of_not_gt
  intro small
  exact bad (represents_of_product_certificate S
    (fun r hr => witnesses r (subset hr)) hh total small)

/-- The exact wide numerical supply carries the product obstruction
simultaneously on all of its subsets. The original cardinality, trimming
term, witness bounds and input threshold are retained. -/
theorem wide_counterexample_budget {n t : ℕ} (ht : 1 ≤ t) (h4 : ¬ 4 ∣ n)
    (hsize : 8 * 9 ^ ((period + 1) * t) < n) (bad : ¬ Represents n) :
    ∃ a c : ℕ, a ≤ 1 ∧ c ≤ 1 ∧ ∃ rs : Finset ℕ,
      rs.card = (16 * (((period + 1) * t) / 211)) *
        ((if n % 3 = 1 then 2 else 9) * (t * survivorLowerBound - (676 - t))) ∧
      (∀ r ∈ rs, Witness n period t (16 * (((period + 1) * t) / 211)) a c r) ∧
      ∀ S : Finset ℕ, S ⊆ rs → ∀ h : ℕ, 0 < h → Norm (h * ∏ r ∈ S, r) →
        86434013 ^ S.card ≤ h * (∏ r ∈ S, Nat.gcd r (∏ s ∈ S.erase r, s)) := by
  obtain ⟨a, c, ha, hc, rs, card, witnesses⟩ := SunSuppliedWindowsA639.wide ht h4 hsize
  refine ⟨a, c, ha, hc, rs, card, witnesses, ?_⟩
  intro S subset h hh total
  exact counterexample_subset_budget rs S witnesses bad subset hh total

end SunProductApplication08fc
