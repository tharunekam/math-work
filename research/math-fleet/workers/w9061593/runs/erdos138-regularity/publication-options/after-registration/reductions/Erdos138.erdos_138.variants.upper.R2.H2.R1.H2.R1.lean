/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
import OMAReductions.R_Erdos138_erdos_138_variants_upper_R2_H2_R1
import Mathlib

/-!
# Separate the cubic density increment for Erdős 138

The registered cube order is three at both k = 4 and k = 5. On this
pair the prime-cyclic quadratic inverse and phase freezing yield a
progression satisfying the specified density gain and length floor.
All larger k keep exactly the original one-step hypotheses.
-/

namespace OMA.R_Erdos138_erdos_138_variants_upper_R2_H2_R1_H2_R1

open Finset

/-- The common cubic case at four and five terms. -/
def H1 : Prop :=
  ∀ k : ℕ, (k = 4 ∨ k = 5) →
  let θ : ℝ := ((2 : ℝ) ^ (2 ^ (3 * 2 ^ (k+7)) : ℕ))⁻¹;
  ∀ M P : ℕ, max (2^500) (1024*k*2^k) ≤ M →
    θ⁻¹ ≤ θ*(M:ℝ)^θ →
    (P+1).Prime → 2*M < P+1 → P+1 ≤ 4*M → ∀ ψ : ℕ → Fin 2,
    let δ : ℝ := (((Icc 1 M).filter (fun t => ψ t = 0)).card : ℝ) / M;
    let s := max 2 (if Odd k then k-2 else k-1);
    ¬ (let F : Fin (P+1) → ℝ := fun x =>
      if 1 ≤ x.val ∧ x.val ≤ M then (if ψ x.val = 0 then 1 else 0) - δ else 0;
    let cube := ∑ x : Fin (P+1), ∑ h : Fin s → Fin (P+1),
      ∏ J : Finset (Fin s), F (x + ∑ j ∈ J, h j);
    cube < ((P+1 : ℕ) : ℝ)^(s+1) * (1/(4096*((k+1 : ℕ):ℝ)^3*(2:ℝ)^k))^(2^s)) →
    ∃ b q m : ℕ, 0 < q ∧ (∀ t, 1 ≤ t → t ≤ m → 1 ≤ b+t*q ∧ b+t*q ≤ M) ∧
      θ*(M:ℝ)^θ ≤ (m:ℝ) ∧
      δ + θ ≤ (((Icc 1 m).filter (fun t => ψ (b+t*q) = 0)).card : ℝ) / m

/-- The density increment at all larger parameters. -/
def H2 : Prop :=
  ∀ k : ℕ, 6 ≤ k →
  let θ : ℝ := ((2 : ℝ) ^ (2 ^ (3 * 2 ^ (k+7)) : ℕ))⁻¹;
  ∀ M P : ℕ, max (2^500) (1024*k*2^k) ≤ M →
    θ⁻¹ ≤ θ*(M:ℝ)^θ →
    (P+1).Prime → 2*M < P+1 → P+1 ≤ 4*M → ∀ ψ : ℕ → Fin 2,
    let δ : ℝ := (((Icc 1 M).filter (fun t => ψ t = 0)).card : ℝ) / M;
    let s := max 2 (if Odd k then k-2 else k-1);
    ¬ (let F : Fin (P+1) → ℝ := fun x =>
      if 1 ≤ x.val ∧ x.val ≤ M then (if ψ x.val = 0 then 1 else 0) - δ else 0;
    let cube := ∑ x : Fin (P+1), ∑ h : Fin s → Fin (P+1),
      ∏ J : Finset (Fin s), F (x + ∑ j ∈ J, h j);
    cube < ((P+1 : ℕ) : ℝ)^(s+1) * (1/(4096*((k+1 : ℕ):ℝ)^3*(2:ℝ)^k))^(2^s)) →
    ∃ b q m : ℕ, 0 < q ∧ (∀ t, 1 ≤ t → t ≤ m → 1 ≤ b+t*q ∧ b+t*q ≤ M) ∧
      θ*(M:ℝ)^θ ≤ (m:ℝ) ∧
      δ + θ ≤ (((Icc 1 m).filter (fun t => ψ (b+t*q) = 0)).card : ℝ) / m

theorem main : H1 → H2 → OMA.R_Erdos138_erdos_138_variants_upper_R2_H2_R1.H2 := by
  intro cubic higher k hk
  by_cases small : k ≤ 5
  · exact cubic k (by omega)
  · exact higher k (by omega)

end OMA.R_Erdos138_erdos_138_variants_upper_R2_H2_R1_H2_R1
