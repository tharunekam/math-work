import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Tactic

namespace W13Shift1069Joint

-- Exact polynomial identity, independent of primality and of the wheel.
theorem shift1069_factor (P : ℤ) :
    452*(504*P^2+1)^2+52-1069 =
      113*(1008*P^2-1)*(1008*P^2+5) := by ring

-- Incompatible extra 113 at shift 1069 and shift 165.
theorem no_113_at_1069_and_165 (P : ℤ)
    (hF : (113 : ℤ) ∣ 1008*P^2-1)
    (hB : (113 : ℤ) ∣ 1008*P^2+1) : False := by
  rcases hF with ⟨f,hf⟩
  rcases hB with ⟨b,hb⟩
  have h : (1008*P^2+1)-(1008*P^2-1)=2 := by ring
  rw [hb,hf] at h
  omega

theorem no_113_at_1069_and_9205_linear (P : ℤ)
    (hF : (113 : ℤ) ∣ 1008*P^2-1)
    (hLM : (113 : ℤ) ∣ (12*P-1)*(12*P+1)) : False := by
  rcases hF with ⟨f,hf⟩
  rcases hLM with ⟨l,hl⟩
  have h : (1008*P^2-1)-7*((12*P-1)*(12*P+1))=6 := by ring
  rw [hf,hl] at h
  omega

theorem no_113_at_1069_and_9205_quad (P : ℤ)
    (hF : (113 : ℤ) ∣ 1008*P^2-1)
    (hC : (113 : ℤ) ∣ 1008*P^2+11) : False := by
  rcases hF with ⟨f,hf⟩
  rcases hC with ⟨c,hc⟩
  have h : (1008*P^2+11)-(1008*P^2-1)=12 := by ring
  rw [hc,hf] at h
  omega

theorem common_shift_divisor_165 {N d : ℤ} (ha : d ∣ N-165)
    (hb : d ∣ N-1069) : d ∣ 904 := by
  have h := dvd_sub ha hb
  have he : (N-165)-(N-1069)=904 := by ring
  rwa [he] at h

theorem common_shift_divisor_9205 {N d : ℤ} (ha : d ∣ N-1069)
    (hb : d ∣ N-9205) : d ∣ 8136 := by
  have h := dvd_sub ha hb
  have he : (N-1069)-(N-9205)=8136 := by ring
  rwa [he] at h

-- Finite check for the small branch X+1 | 1008 of X^3+1=1008*P^2.
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem cube1008_minus_certificate : ∀ d : Fin 1009,
    0 < (d : ℕ) → 1008 % (d : ℕ) = 0 →
    ((d : ℕ)-1)^3+1 ≠ 1008 * (Nat.sqrt ((((d : ℕ)-1)^3+1)/1008))^2 := by
  decide

theorem no_113_in_G : ∀ p : Fin 113,
    (1008*(p : ℕ)^2+5)%113 ≠ 0 := by decide

theorem no_19_in_G : ∀ p : Fin 19,
    (1008*(p : ℕ)^2+5)%19 ≠ 0 := by decide

theorem residue17_split : ∀ p : Fin 17,
    let P := (p : ℕ)
    let N := 452*(504*P^2+1)^2+52
    (N%17=13 ∨ N%17=15) →
      (1008*P^2-1)%17 ≠ 0 ∧
      ((1008*P^2+5)%17=0 ↔ N%17=15) := by decide

-- Product bounds abstracted from the actual divisor-count identity.
theorem core_cap {T u v : ℕ} (hu : 2 ≤ u) (hv : 2 ≤ v)
    (h : T*(u*v) ≤ 1071) : T ≤ 267 := by
  have hp : 2*2 ≤ u*v := Nat.mul_le_mul hu hv
  have ht := Nat.mul_le_mul_left T hp
  omega

theorem prime_forcing_budget {T u v : ℕ} (hT : 134 ≤ T)
    (hu : 2 ≤ u) (hv : 2 ≤ v) (h : T*(u*v) ≤ 1071) :
    u < 4 ∧ v < 4 := by
  constructor
  · by_contra! h4
    have hp : 4*2 ≤ u*v := Nat.mul_le_mul h4 hv
    have ht := Nat.mul_le_mul_left T hp
    omega
  · by_contra! h4
    have hp : 2*4 ≤ u*v := Nat.mul_le_mul hu h4
    have ht := Nat.mul_le_mul_left T hp
    omega

#print axioms shift1069_factor
#print axioms no_113_at_1069_and_165
#print axioms no_113_at_1069_and_9205_linear
#print axioms no_113_at_1069_and_9205_quad
#print axioms common_shift_divisor_165
#print axioms common_shift_divisor_9205
#print axioms cube1008_minus_certificate
#print axioms no_113_in_G
#print axioms no_19_in_G
#print axioms residue17_split
#print axioms core_cap
#print axioms prime_forcing_budget
end W13Shift1069Joint
