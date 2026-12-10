import lemmas.WeightedSidonBridgeC022
import Mathlib.Data.Nat.Dist

/-!
# Recoverable long transport of separated marked pairs

Session `sess-20261210-0111-c022`.  This formalizes the exact long flip from
e7c4's `sumset.md`, section 3, and polarized-9c42's `polarized.md`, section 4.
The endpoint-code interface and consistency argument are due to session3727,
building on W96.  For actual marks `a < c < z < t`, the two long labels are
`z - a` and `t - c`.  Sorting them preserves their endpoint product weight,
and the sorted pair recovers all four original marks.

All weights below are natural numbers.  These are finite endpoint identities;
no asymptotic consequence or registered parent theorem is asserted.
-/

namespace LongMixedTransportC022

open EndpointGapInvolution

/-- The canonical increasing arrangement of the two cross-gap labels. -/
def transport (a c z t : ℕ) : ℕ × ℕ :=
  (min (z - a) (t - c), max (z - a) (t - c))

/-- Both cross-gap labels are positive for separated increasing pairs. -/
theorem transport_pos {a c z t : ℕ}
    (hac : a < c) (hcz : c < z) (hzt : z < t) :
    0 < (transport a c z t).1 ∧ 0 < (transport a c z t).2 := by
  dsimp [transport]
  omega

/-- The sorted outputs keep the exact distance between the original gaps. -/
theorem transport_dist {a c z t : ℕ}
    (hac : a < c) (hcz : c < z) (hzt : z < t) :
    Nat.dist (transport a c z t).1 (transport a c z t).2 =
      Nat.dist (c - a) (t - z) := by
  simp only [transport, Nat.dist]
  omega

/-- In one of the two orientations, the two long labels recover their
original lower and upper marked endpoints exactly. -/
theorem transport_endpoints {b : ℕ → ℕ} (code : Consistent b)
    {a c z t : ℕ} (ha : Mark b a) (hc : Mark b c)
    (hz : Mark b z) (ht : Mark b t)
    (hac : a < c) (hcz : c < z) (hzt : z < t) :
    ((b (transport a c z t).1 = a ∧
        b (transport a c z t).1 + (transport a c z t).1 = z) ∧
      (b (transport a c z t).2 = c ∧
        b (transport a c z t).2 + (transport a c z t).2 = t)) ∨
    ((b (transport a c z t).1 = c ∧
        b (transport a c z t).1 + (transport a c z t).1 = t) ∧
      (b (transport a c z t).2 = a ∧
        b (transport a c z t).2 + (transport a c z t).2 = z)) := by
  have hp : b (z - a) = a := difference code ha hz (by omega)
  have hr : b (t - c) = c := difference code hc ht (by omega)
  by_cases h : z - a ≤ t - c
  · left
    simp only [transport, min_eq_left h, max_eq_right h]
    exact ⟨⟨hp, by omega⟩, ⟨hr, by omega⟩⟩
  · right
    have h' : t - c ≤ z - a := by omega
    simp only [transport, min_eq_right h', max_eq_left h']
    exact ⟨⟨hr, by omega⟩, ⟨hp, by omega⟩⟩

/-- Consistency forbids equal long labels, since their lower marks differ. -/
theorem transport_lt {b : ℕ → ℕ} (code : Consistent b)
    {a c z t : ℕ} (ha : Mark b a) (hc : Mark b c)
    (hz : Mark b z) (ht : Mark b t)
    (hac : a < c) (hcz : c < z) (hzt : z < t) :
    (transport a c z t).1 < (transport a c z t).2 := by
  have hp : b (z - a) = a := difference code ha hz (by omega)
  have hr : b (t - c) = c := difference code hc ht (by omega)
  have hne : z - a ≠ t - c := by
    intro h
    rw [h, hr] at hp
    omega
  dsimp [transport]
  omega

/-- The transported pair has positive distance. -/
theorem transport_dist_pos {b : ℕ → ℕ} (code : Consistent b)
    {a c z t : ℕ} (ha : Mark b a) (hc : Mark b c)
    (hz : Mark b z) (ht : Mark b t)
    (hac : a < c) (hcz : c < z) (hzt : z < t) :
    0 < Nat.dist (transport a c z t).1 (transport a c z t).2 := by
  exact Nat.dist_pos_of_ne (Nat.ne_of_lt (transport_lt code ha hc hz ht hac hcz hzt))

/-- Both output labels are represented by positive lower endpoints. -/
theorem transport_represented {b : ℕ → ℕ} (code : Consistent b)
    {a c z t : ℕ} (ha : Mark b a) (hc : Mark b c)
    (hz : Mark b z) (ht : Mark b t)
    (hac : a < c) (hcz : c < z) (hzt : z < t) :
    0 < b (transport a c z t).1 ∧ 0 < b (transport a c z t).2 := by
  have ha0 : 0 < a := by
    obtain ⟨i, hi, hbi, hai⟩ := ha
    omega
  have hc0 : 0 < c := by omega
  rcases transport_endpoints code ha hc hz ht hac hcz hzt with h | h
  · rw [h.1.1, h.2.1]
    exact ⟨ha0, hc0⟩
  · rw [h.1.1, h.2.1]
    exact ⟨hc0, ha0⟩

/-- Sorting the output labels preserves the exact product of endpoint weights. -/
theorem transport_weight {b : ℕ → ℕ} (code : Consistent b) (w : ℕ → ℕ)
    {a c z t : ℕ} (ha : Mark b a) (hc : Mark b c)
    (hz : Mark b z) (ht : Mark b t)
    (hac : a < c) (hcz : c < z) (hzt : z < t) :
    w (b (transport a c z t).1) * w (b (transport a c z t).2) = w a * w c := by
  rcases transport_endpoints code ha hc hz ht hac hcz hzt with h | h
  · rw [h.1.1, h.2.1]
  · rw [h.1.1, h.2.1]
    exact Nat.mul_comm _ _

/-- Recover the two increasing lower marks and the two increasing upper marks
from the canonical unordered output alone. -/
theorem transport_recover {b : ℕ → ℕ} (code : Consistent b)
    {a c z t : ℕ} (ha : Mark b a) (hc : Mark b c)
    (hz : Mark b z) (ht : Mark b t)
    (hac : a < c) (hcz : c < z) (hzt : z < t) :
    min (b (transport a c z t).1) (b (transport a c z t).2) = a ∧
      max (b (transport a c z t).1) (b (transport a c z t).2) = c ∧
      min (b (transport a c z t).1 + (transport a c z t).1)
        (b (transport a c z t).2 + (transport a c z t).2) = z ∧
      max (b (transport a c z t).1 + (transport a c z t).1)
        (b (transport a c z t).2 + (transport a c z t).2) = t := by
  rcases transport_endpoints code ha hc hz ht hac hcz hzt with h | h
  · refine ⟨?_, ?_, ?_, ?_⟩
    · rw [h.1.1, h.2.1]
      omega
    · rw [h.1.1, h.2.1]
      omega
    · rw [h.1.2, h.2.2]
      omega
    · rw [h.1.2, h.2.2]
      omega
  · refine ⟨?_, ?_, ?_, ?_⟩
    · rw [h.1.1, h.2.1]
      omega
    · rw [h.1.1, h.2.1]
      omega
    · rw [h.1.2, h.2.2]
      omega
    · rw [h.1.2, h.2.2]
      omega

/-- Two separated increasing marked quadruples with the same canonical
transport have the same four endpoints. -/
theorem transport_injective {b : ℕ → ℕ} (code : Consistent b)
    {a c z t a' c' z' t' : ℕ}
    (ha : Mark b a) (hc : Mark b c) (hz : Mark b z) (ht : Mark b t)
    (ha' : Mark b a') (hc' : Mark b c') (hz' : Mark b z') (ht' : Mark b t')
    (hac : a < c) (hcz : c < z) (hzt : z < t)
    (hac' : a' < c') (hcz' : c' < z') (hzt' : z' < t')
    (heq : transport a c z t = transport a' c' z' t') :
    a = a' ∧ c = c' ∧ z = z' ∧ t = t' := by
  have h := transport_recover code ha hc hz ht hac hcz hzt
  have h' := transport_recover code ha' hc' hz' ht' hac' hcz' hzt'
  rw [heq] at h
  exact ⟨h.1.symm.trans h'.1, h.2.1.symm.trans h'.2.1,
    h.2.2.1.symm.trans h'.2.2.1, h.2.2.2.symm.trans h'.2.2.2⟩

/-- Both transported lower endpoints retain the low-prefix bound. -/
theorem transport_lower_bounds {b : ℕ → ℕ} (code : Consistent b)
    {a c z t H : ℕ} (ha : Mark b a) (hc : Mark b c)
    (hz : Mark b z) (ht : Mark b t)
    (hac : a < c) (hcz : c < z) (hzt : z < t)
    (haH : a ≤ H) (hcH : c ≤ H) :
    b (transport a c z t).1 ≤ H ∧ b (transport a c z t).2 ≤ H := by
  rcases transport_endpoints code ha hc hz ht hac hcz hzt with h | h
  · rw [h.1.1, h.2.1]
    exact ⟨haH, hcH⟩
  · rw [h.1.1, h.2.1]
    exact ⟨hcH, haH⟩

/-- Physical bounds for the long labels, with natural subtraction at the
lower boundary justified by the separation hypothesis `H ≤ B`. -/
theorem transport_bounds {a c z t H B C : ℕ}
    (haH : a ≤ H) (hcH : c ≤ H)
    (hBz : B < z) (hzC : z ≤ C) (hBt : B < t) (htC : t ≤ C)
    (hHB : H ≤ B) :
    B - H < (transport a c z t).1 ∧ (transport a c z t).1 ≤ C ∧
      B - H < (transport a c z t).2 ∧ (transport a c z t).2 ≤ C := by
  dsimp [transport]
  omega

end LongMixedTransportC022

#print axioms LongMixedTransportC022.transport_pos
#print axioms LongMixedTransportC022.transport_dist
#print axioms LongMixedTransportC022.transport_endpoints
#print axioms LongMixedTransportC022.transport_lt
#print axioms LongMixedTransportC022.transport_dist_pos
#print axioms LongMixedTransportC022.transport_represented
#print axioms LongMixedTransportC022.transport_weight
#print axioms LongMixedTransportC022.transport_recover
#print axioms LongMixedTransportC022.transport_injective
#print axioms LongMixedTransportC022.transport_lower_bounds
#print axioms LongMixedTransportC022.transport_bounds
