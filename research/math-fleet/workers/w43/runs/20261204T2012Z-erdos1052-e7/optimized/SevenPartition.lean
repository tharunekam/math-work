import Mathlib.Data.Finset.Insert
import Lean.Elab.Tactic.Omega
/-! Arithmetic partition of the exact exponent-seven target hypotheses. -/
namespace MathFleet.W43
theorem binary_partition (a : ℕ)
    (hs : ∀ d, 10 ≤ d → d ≤ 257 → d ∉ ({11, 13} : Finset ℕ) → a % (2*d) ≠ d)
    (hf : ∀ d ∈ ({512,1024,2048,4096,8192,16384,32768,65536,131072,262144,524288} : Finset ℕ), a % (2*d) ≠ d) :
    a % 2 = 1 ∨ a % 4 = 2 ∨ a % 8 = 4 ∨ a % 16 = 8 ∨ 1048576 ∣ a := by
  by_cases h1 : a % 2 = 1
  · exact Or.inl h1
  apply Or.inr
  by_cases h2 : a % 4 = 2
  · exact Or.inl h2
  apply Or.inr
  by_cases h3 : a % 8 = 4
  · exact Or.inl h3
  apply Or.inr
  by_cases h4 : a % 16 = 8
  · exact Or.inl h4
  apply Or.inr
  have h16 : 16 ∣ a := by omega
  have e16 := hs 16 (by decide) (by decide) (by decide)
  have h32 : 32 ∣ a := by
    clear * - h16 e16
    omega
  have e32 := hs 32 (by decide) (by decide) (by decide)
  have h64 : 64 ∣ a := by
    clear * - h32 e32
    omega
  have e64 := hs 64 (by decide) (by decide) (by decide)
  have h128 : 128 ∣ a := by
    clear * - h64 e64
    omega
  have e128 := hs 128 (by decide) (by decide) (by decide)
  have h256 : 256 ∣ a := by
    clear * - h128 e128
    omega
  have e256 := hs 256 (by decide) (by decide) (by decide)
  have h512 : 512 ∣ a := by
    clear * - h256 e256
    omega
  have e512 := hf 512 (by decide)
  have h1024 : 1024 ∣ a := by
    clear * - h512 e512
    omega
  have e1024 := hf 1024 (by decide)
  have h2048 : 2048 ∣ a := by
    clear * - h1024 e1024
    omega
  have e2048 := hf 2048 (by decide)
  have h4096 : 4096 ∣ a := by
    clear * - h2048 e2048
    omega
  have e4096 := hf 4096 (by decide)
  have h8192 : 8192 ∣ a := by
    clear * - h4096 e4096
    omega
  have e8192 := hf 8192 (by decide)
  have h16384 : 16384 ∣ a := by
    clear * - h8192 e8192
    omega
  have e16384 := hf 16384 (by decide)
  have h32768 : 32768 ∣ a := by
    clear * - h16384 e16384
    omega
  have e32768 := hf 32768 (by decide)
  have h65536 : 65536 ∣ a := by
    clear * - h32768 e32768
    omega
  have e65536 := hf 65536 (by decide)
  have h131072 : 131072 ∣ a := by
    clear * - h65536 e65536
    omega
  have e131072 := hf 131072 (by decide)
  have h262144 : 262144 ∣ a := by
    clear * - h131072 e131072
    omega
  have e262144 := hf 262144 (by decide)
  have h524288 : 524288 ∣ a := by
    clear * - h262144 e262144
    omega
  have e524288 := hf 524288 (by decide)
  have h1048576 : 1048576 ∣ a := by
    clear * - h524288 e524288
    omega
  exact h1048576
end MathFleet.W43
#print axioms MathFleet.W43.binary_partition
