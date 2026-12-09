import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Tactic

namespace W13Joint1659205

-- Core valuation incompatibilities follow from exact polynomial identities.
theorem no_joint_twentyfive (P : ℤ)
    (ha : (25 : ℤ) ∣ 336*P^2+1)
    (hb : (25 : ℤ) ∣ (12*P-1)*(12*P+1)) : False := by
  rcases ha with ⟨a,ha⟩
  rcases hb with ⟨b,hb⟩
  have h : 3*(336*P^2+1)-7*((12*P-1)*(12*P+1)) = 10 := by ring
  rw [ha,hb] at h
  omega

theorem no_joint_113_linear (P : ℤ)
    (ha : (113 : ℤ) ∣ 1008*P^2+1)
    (hb : (113 : ℤ) ∣ (12*P-1)*(12*P+1)) : False := by
  rcases ha with ⟨a,ha⟩
  rcases hb with ⟨b,hb⟩
  have h : (1008*P^2+1)-7*((12*P-1)*(12*P+1)) = 8 := by ring
  rw [ha,hb] at h
  omega

theorem no_joint_113_quad (P : ℤ)
    (ha : (113 : ℤ) ∣ 1008*P^2+1)
    (hb : (113 : ℤ) ∣ 1008*P^2+11) : False := by
  rcases ha with ⟨a,ha⟩
  rcases hb with ⟨b,hb⟩
  have h : (1008*P^2+11)-(1008*P^2+1) = 10 := by ring
  rw [ha,hb] at h
  omega

theorem common_shift_divisor {N d : ℤ} (ha : d ∣ N-165)
    (hb : d ∣ N-9205) : d ∣ 9040 := by
  have h := dvd_sub ha hb
  have he : (N-165)-(N-9205)=9040 := by ring
  rwa [he] at h

-- The generic prime-parameter factorization is established in README.
-- These finite certificates reject all possible cube residual equations
-- once d=X-1 is a positive divisor of C.
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem cube336_certificate : ∀ d : Fin 337,
    0 < (d : ℕ) → 336 % (d : ℕ) = 0 →
    ((d : ℕ)+1)^3-1 ≠ 336 * (Nat.sqrt ((((d : ℕ)+1)^3-1)/336))^2 := by
  decide

-- Explicitly test the square quotient rather than assuming primality.
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem cube1008_certificate : ∀ d : Fin 1009,
    0 < (d : ℕ) → 1008 % (d : ℕ) = 0 →
    ((d : ℕ)+1)^3-1 ≠ 1008 * (Nat.sqrt ((((d : ℕ)+1)^3-1)/1008))^2 := by
  decide

theorem five_lifts_exclusive : ∀ p : Fin 25,
    ¬ ((336*(p : ℕ)^2+1)%25=0 ∧
      (144*(p : ℕ)^2+24)%25=0) := by decide

theorem no_113_in_A : ∀ p : Fin 113,
    (336*(p : ℕ)^2+1)%113 ≠ 0 := by decide

#print axioms no_joint_twentyfive
#print axioms no_joint_113_linear
#print axioms no_joint_113_quad
#print axioms common_shift_divisor
#print axioms cube336_certificate
#print axioms cube1008_certificate
#print axioms five_lifts_exclusive
#print axioms no_113_in_A
end W13Joint1659205
