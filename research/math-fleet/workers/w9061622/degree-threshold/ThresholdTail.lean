import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Finite integral threshold bounds from C₄-free common-neighbor energy. -/
namespace Erdos552.ThresholdTail

/-- Restrict the integer centered-energy inequality to a degree threshold class.
`x v` counts the neighbors in the class and `g v` is the full degree. -/
theorem integer_tail_from_energy {V : Type*} (U S : Finset V) (hSU : S ⊆ U)
    (g x : V → ℕ) (N D B K : ℕ) (hs : 0 < S.card)
    (row : ∀ v ∈ S, D ≤ g v ∧ x v ≤ B)
    (energy : (∑ v ∈ U, (S.card * g v - N * x v) ^ 2) ≤
      S.card * (K * N * (N - S.card))) :
    (S.card * D - N * B) ^ 2 ≤ K * N * (N - S.card) := by
  have point (v) (hv : v ∈ S) :
      (S.card * D - N * B) ^ 2 ≤ (S.card * g v - N * x v) ^ 2 := by
    obtain ⟨hD, hB⟩ := row v hv
    have h₁ := Nat.mul_le_mul_left S.card hD
    have h₂ := Nat.mul_le_mul_left N hB
    apply Nat.pow_le_pow_left
    omega
  have hconst := Finset.sum_le_sum point
  have hsum : (∑ v ∈ S, (S.card * g v - N * x v) ^ 2) ≤
      ∑ v ∈ U, (S.card * g v - N * x v) ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg hSU (by intros; exact Nat.zero_le _)
  have h : S.card * (S.card * D - N * B) ^ 2 ≤
      S.card * (K * N * (N-S.card)) := by
    simpa using (hconst.trans hsum).trans energy
  exact Nat.le_of_mul_le_mul_left h hs

/-- The class-induced degree floor with the parity correction. Here `w` is the
sum of neighboring excess degrees, and `e` is the leave degree. -/
theorem class_degree_floor (d j m r e w x : ℕ) (hd : 2 ≤ d) (hm : 0 < m) (hj : m ≤ j)
    (capacity : e + (d - 1) * j + w = r) (parity : (d + j) % 2 ≤ e) (weight : m*x ≤ w) :
    x ≤ (r - (d - 1)*m - ((d+m)%2)) / m := by
  have ha : (d - 1)*m + ((d+m)%2) ≤ (d-1)*j + ((d+j)%2) := by
    by_cases hj' : j = m
    · simp [hj']
    · have ha : (d-1)*(m+1) ≤ (d-1)*j := Nat.mul_le_mul_left _ (by omega)
      rw [Nat.mul_add, Nat.mul_one] at ha
      omega
  apply (Nat.le_div_iff_mul_le hm).2
  rw [Nat.mul_comm x m]
  omega

/-- Use both sides of a nonempty threshold cut. `X` counts internal ordered
edges, and `vS`, `vT` are the degree sums on either side. The supplied squared
Rayleigh bound follows from Cauchy–Schwarz and centered adjacency energy. -/
theorem signed_tail_from_moments (s t D B K X vS vT : ℤ) (hs : 0 < s) (ht : 0 ≤ t)
    (hK : 0 ≤ K) (hX : X ≤ s*B) (hS : s*D ≤ vS) (hT : vT ≤ t*(D-1))
    (rayleigh : ((s+t)^2*X-s*(s+2*t)*vS+s^2*vT)^2 ≤ K*((s+t)*s*t)^2) :
    (max 0 ((s+t)*s*D+s*t-(s+t)^2*B))^2 ≤ K*((s+t)*t)^2 := by
  let c := (s+t)*s*D+s*t-(s+t)^2*B
  let Q := (s+t)^2*X-s*(s+2*t)*vS+s^2*vT
  change (max 0 c)^2 ≤ _
  change Q^2 ≤ _ at rayleigh
  have h₁ := mul_le_mul_of_nonneg_left hX (sq_nonneg (s+t))
  have h₂ := mul_le_mul_of_nonneg_left hS (mul_nonneg hs.le (show 0 ≤ s+2*t by omega))
  have h₃ := mul_le_mul_of_nonneg_left hT (sq_nonneg s)
  have hQ : Q ≤ -(s*c) := calc
    Q ≤ (s+t)^2*(s*B) - s*(s+2*t)*(s*D) + s^2*(t*(D-1)) := by
      dsimp [Q]; linarith only [h₁, h₂, h₃]
    _ = -(s*c) := by dsimp [c]; ring
  by_cases hc : 0 ≤ c
  · rw [max_eq_right hc]
    have hsc := mul_nonneg hs.le hc
    have hprod := mul_nonneg (show 0 ≤ -Q-s*c by omega) (show 0 ≤ -Q+s*c by omega)
    have hsq : (s*c)^2 ≤ Q^2 := by nlinarith only [hprod]
    have h : s^2*c^2 ≤ s^2*(K*((s+t)*t)^2) := calc
      s^2*c^2 = (s*c)^2 := by ring
      _ ≤ K*((s+t)*s*t)^2 := hsq.trans rayleigh
      _ = s^2*(K*((s+t)*t)^2) := by ring
    exact le_of_mul_le_mul_left h (sq_pos_of_pos hs)
  · rw [max_eq_left (by omega : c ≤ 0)]
    simpa using mul_nonneg hK (sq_nonneg ((s+t)*t))

end Erdos552.ThresholdTail

#print axioms Erdos552.ThresholdTail.integer_tail_from_energy
#print axioms Erdos552.ThresholdTail.class_degree_floor

#print axioms Erdos552.ThresholdTail.signed_tail_from_moments
