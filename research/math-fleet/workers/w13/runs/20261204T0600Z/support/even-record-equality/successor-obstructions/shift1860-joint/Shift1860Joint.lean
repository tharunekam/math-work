import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Tactic

namespace W13Shift1860Joint

theorem factor_identity (P : ℤ) :
    452*(504*P^2+1)^2+52-1860 =
      1356*(504*P^2-1)*(168*P^2+1) := by ring

theorem common_factor_dvd_four (P d : ℤ)
    (ha : d ∣ 504*P^2-1) (hb : d ∣ 168*P^2+1) : d ∣ 4 := by
  rcases ha with ⟨a, ha⟩
  rcases hb with ⟨b, hb⟩
  refine ⟨3*b-a, ?_⟩
  calc
    4 = 3*(168*P^2+1)-(504*P^2-1) := by ring
    _ = d*(3*b-a) := by rw [ha,hb]; ring

-- A shift-independent bridge: two congruences modulo p² cannot coexist
-- if their offset difference is not divisible by p².
theorem incompatible_shifts (N j k q : ℤ)
    (h : ¬ q^2 ∣ k-j) (hj : q^2 ∣ N-j) (hk : q^2 ∣ N-k) : False := by
  apply h
  have hd := dvd_sub hj hk
  have he : (N-j)-(N-k)=k-j := by ring
  rwa [he] at hd

theorem no_extra_five_165_1860 (N : ℤ)
    (h1 : (5 : ℤ)^2 ∣ N-165) (h2 : (5 : ℤ)^2 ∣ N-1860) : False := by
  exact incompatible_shifts N 165 1860 5 (by decide) h1 h2

theorem no_extra_five_1860_9205 (N : ℤ)
    (h1 : (5 : ℤ)^2 ∣ N-1860) (h2 : (5 : ℤ)^2 ∣ N-9205) : False := by
  exact incompatible_shifts N 1860 9205 5 (by decide) h1 h2

theorem no_extra_113_165_1860 (N : ℤ)
    (h1 : (113 : ℤ)^2 ∣ N-165) (h2 : (113 : ℤ)^2 ∣ N-1860) : False := by
  exact incompatible_shifts N 165 1860 113 (by decide) h1 h2

theorem no_extra_113_1069_1860 (N : ℤ)
    (h1 : (113 : ℤ)^2 ∣ N-1069) (h2 : (113 : ℤ)^2 ∣ N-1860) : False := by
  exact incompatible_shifts N 1069 1860 113 (by decide) h1 h2

theorem no_extra_113_1860_9205 (N : ℤ)
    (h1 : (113 : ℤ)^2 ∣ N-1860) (h2 : (113 : ℤ)^2 ∣ N-9205) : False := by
  exact incompatible_shifts N 1860 9205 113 (by decide) h1 h2

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem cube504_minus_certificate : ∀ d : Fin 505,
    0 < (d : ℕ) → 504 % (d : ℕ) = 0 →
    ((d : ℕ)-1)^3+1 ≠ 504 * (Nat.sqrt ((((d : ℕ)-1)^3+1)/504))^2 := by
  decide

theorem no_113_in_B : ∀ p : Fin 113,
    (168*(p : ℕ)^2+1)%113 ≠ 0 := by decide

theorem core_cap {M u v : ℕ} (hu : 2 ≤ u) (hv : 2 ≤ v)
    (h : 6*M*(u*v) ≤ 1862) : M ≤ 77 := by
  have hp : 2*2 ≤ u*v := Nat.mul_le_mul hu hv
  have ht := Nat.mul_le_mul_left (6*M) hp
  omega

theorem prime_forcing_budget {M u v : ℕ} (hM : 39 ≤ M)
    (hu : 2 ≤ u) (hv : 2 ≤ v) (h : 6*M*(u*v) ≤ 1862) :
    u < 4 ∧ v < 4 := by
  constructor
  · by_contra! h4
    have hp : 4*2 ≤ u*v := Nat.mul_le_mul h4 hv
    have ht := Nat.mul_le_mul_left (6*M) hp
    omega
  · by_contra! h4
    have hp : 2*4 ≤ u*v := Nat.mul_le_mul hu h4
    have ht := Nat.mul_le_mul_left (6*M) hp
    omega

#print axioms factor_identity
#print axioms common_factor_dvd_four
#print axioms incompatible_shifts
#print axioms no_extra_five_165_1860
#print axioms no_extra_five_1860_9205
#print axioms no_extra_113_165_1860
#print axioms no_extra_113_1069_1860
#print axioms no_extra_113_1860_9205
#print axioms cube504_minus_certificate
#print axioms no_113_in_B
#print axioms core_cap
#print axioms prime_forcing_budget
end W13Shift1860Joint
