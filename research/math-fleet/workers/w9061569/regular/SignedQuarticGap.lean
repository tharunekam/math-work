import Mathlib

namespace Erdos552

/-- A bounded second moment supplies a positive mass of positive integer
    entries; this scalar consequence is used before discarding bad pairs. -/
theorem signed_quartic_support_mass (x m p : ℝ)
    (hx : 48/100 ≤ x) (hm : 0 ≤ m) (hm1 : m ≤ 1)
    (hp : 0 ≤ p) (hc : x^2 ≤ p*m) : 201/1000 < p := by
  have hpm := mul_nonneg hp (show 0 ≤ 1-m by linarith)
  have hs := mul_nonneg (show 0 ≤ x-48/100 by linarith)
    (show 0 ≤ x+48/100 by linarith)
  nlinarith

/-- The signed means still satisfy the same affine rigidity gap. -/
theorem signed_quartic_mean_gap (x0 x y : ℝ)
    (hx0 : 48/100 ≤ x0) (hx1 : x0 ≤ 551/1000)
    (hxlo : x0-51/1000 ≤ x) (hxhi : x ≤ x0)
    (hy : y ≤ 401/1000) :
    0 < x ∧ y < x ∧ x+y < 1 := by
  constructor
  · linarith
  constructor <;> linarith

/-- Exact signed row/edge elimination. -/
theorem signed_quartic_row_ledger (d s q b l H : ℝ)
    (hr : s^2=s+2*q+b*s+l*d) (he : l*d=H+q+q*b) :
    (s+q)*b=s^2-s-3*q-H := by linarith [hr,he]

/-- Explicit finite coefficient gap, with triangle-edge proportion <= 1/20. -/
theorem signed_quartic_coefficients (d s q H b l : ℝ)
    (hd : 10000 ≤ d) (hslo : 499*d/1000 ≤ s) (hshi : s ≤ d/2)
    (hqlo : 0 ≤ q) (hqhi : q ≤ d/20) (hHlo : 0 ≤ H) (hHhi : H ≤ d^2/50)
    (hb : (s+q)*b=s^2-s-3*q-H)
    (hl : l*d=H+q+q*b) :
    41*d/100 ≤ b ∧ b ≤ s ∧ 0 ≤ l ∧ l ≤ 46*d/1000 := by
  have hd0 : 0 < d := by linarith
  have hs0 : 0 < s := by linarith
  have hsQ : 0 < s+q := by linarith
  have hsq := mul_nonneg (show 0 ≤ s-499*d/1000 by linarith)
    (show 0 ≤ s+499*d/1000 by linarith)
  have hd2 := mul_nonneg (show 0 ≤ d-10000 by linarith) (le_of_lt hd0)
  have hblo : 41*d/100 ≤ b := by
    by_contra hn
    have hm := mul_pos hsQ (show 0 < 41*d/100-b by linarith)
    have hcap := mul_nonneg (le_of_lt hd0) (show 0 ≤ 55*d/100-s-q by linarith)
    nlinarith
  have hbhi : b ≤ s := by
    by_contra hn
    have hm := mul_pos hsQ (show 0 < b-s by linarith)
    have hqS := mul_nonneg hqlo (le_of_lt hs0)
    nlinarith
  have hl0 : 0 ≤ l := by
    by_contra hn
    have hm := mul_pos hd0 (show 0 < -l by linarith)
    have hqb := mul_nonneg hqlo (show 0 ≤ b by linarith)
    nlinarith
  have hlhi : l ≤ 46*d/1000 := by
    by_contra hn
    have hm := mul_pos hd0 (show 0 < l-46*d/1000 by linarith)
    have h1 := mul_nonneg hqlo (show 0 ≤ d/2-b by linarith)
    have h2 := mul_nonneg (le_of_lt hd0) (show 0 ≤ d/20-q by linarith)
    nlinarith
  exact ⟨hblo,hbhi,hl0,hlhi⟩

/-- Two common-positive-neighbor lower bounds exceed all nonpositive-pair
    entries under the same finite coefficients. -/
theorem signed_quartic_overlap (d s q b l : ℝ)
    (hd : 0 < d) (hs : s ≤ d/2) (hq : q ≤ d/20)
    (hb : 41*d/100 ≤ b) (hl : l ≤ 46*d/1000) :
    l < 2*b-s-5*q := by linarith

/-- If the positive distance graph is a union of equal cliques, then the
    row ledger forces zero triangle degree. -/
theorem signed_quartic_clique_zero (s q H b : ℝ)
    (hs : 0 ≤ s) (hq : 0 ≤ q) (hH : 0 ≤ H)
    (hb : b=s+q-1) (he : (s+q)*b=s^2-s-3*q-H) : q=0 := by
  have hm := mul_nonneg hs hq
  rw [hb] at he
  nlinarith [sq_nonneg q]

end Erdos552

#print axioms Erdos552.signed_quartic_support_mass
#print axioms Erdos552.signed_quartic_mean_gap
#print axioms Erdos552.signed_quartic_row_ledger
#print axioms Erdos552.signed_quartic_coefficients
#print axioms Erdos552.signed_quartic_overlap
#print axioms Erdos552.signed_quartic_clique_zero
