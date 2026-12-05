module

public import GroupEscape
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

public section

namespace A154258.Lifting

/-- Direct product-fiber bounds (rather than marginal maxima) can be
used by the simultaneous group escape argument. -/
theorem group_escape_direct_caps {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
    (S : Finset ι) (T : Finset κ) (Q : Finset ℕ)
    (u : ∀ p : ℕ, ι → ZMod p) (v : ∀ p : ℕ, κ → ZMod p)
    (bad : ∀ p : ℕ, ZMod p) (cap : ℕ → ℕ)
    (hc : ∀ p ∈ Q,
      ((S.product T).filter (fun z => u p z.1 + v p z.2 = bad p)).card ≤ cap p)
    (hbudget : ∑ p ∈ Q, cap p < S.card * T.card) :
    ∃ i ∈ S, ∃ j ∈ T, ∀ p ∈ Q, u p i + v p j ≠ bad p := by
  classical
  let A (p : ℕ) := (S.product T).filter (fun z => u p z.1 + v p z.2 = bad p)
  have hsum : (∑ p ∈ Q, (A p).card) < (S.product T).card := calc
    _ ≤ ∑ p ∈ Q, cap p := Finset.sum_le_sum hc
    _ < _ := lt_of_lt_of_eq hbudget (Finset.card_product S T).symm
  obtain ⟨z, hz, hgood⟩ := simultaneous_escape (S.product T) Q A hsum
  have hm := Finset.mem_product.mp hz
  exact ⟨z.1, hm.1, z.2, hm.2,
    fun p hp he => hgood p hp (Finset.mem_filter.mpr ⟨hz, he⟩)⟩

/-- Arithmetic normalization for the proposed odd product-fiber bound.
This is independent of the unresolved Fibonacci moment argument. -/
theorem odd_fiber_weight_mono {q d : ℚ} (hq : 2 ≤ q) (hqd : q ≤ d) :
    (2*d-2)/d^2 ≤ (2*q-2)/q^2 := by
  have hq0 : 0 < q := by linarith
  have hd0 : 0 < d := by linarith
  have hprod : 0 ≤ d*q-d-q := by
    nlinarith [mul_nonneg (show 0 ≤ d-2 by linarith)
      (show 0 ≤ q-2 by linarith)]
  apply (div_le_div_iff₀ (pow_pos hd0 2) (pow_pos hq0 2)).2
  nlinarith [mul_nonneg (sub_nonneg.mpr hqd) hprod]

/-- Once the sharper fiber bound supplies the cardinal budget, at least
(q+3)/2 periods must share the odd factor q. -/
theorem odd_group_card_lower (q k : ℕ) (hq : 3 ≤ q) (hodd : q % 2 = 1)
    (hcover : (q : ℚ)^2 ≤ (k : ℚ)*(2*(q : ℚ)-2)) :
    (q+3)/2 ≤ k := by
  by_contra! h
  have hk : 2*k ≤ q+1 := by omega
  have hk' : 2*(k : ℚ) ≤ (q : ℚ)+1 := by exact_mod_cast hk
  have hq' : (3 : ℚ) ≤ (q : ℚ) := by exact_mod_cast hq
  nlinarith [mul_nonneg (sub_nonneg.mpr hk')
    (show 0 ≤ (q : ℚ)-1 by linarith)]

end A154258.Lifting

#print axioms A154258.Lifting.group_escape_direct_caps
#print axioms A154258.Lifting.odd_fiber_weight_mono
#print axioms A154258.Lifting.odd_group_card_lower
