import CountInvariance

namespace Ramsey552.RegularCutTotal

open Ramsey552.CountInvariance

/-- Bounds on both shores of a regular cut imply the numerical factor inequality. -/
theorem regularCutTotal {q e k j s t : Nat} (hk : k ≤ j)
    (hs : q + e ≤ j * s) (ht : q + e ≤ j * t) :
    q + e + k * t ≤ k * s + j * t := by
  by_cases hst : s ≤ t
  · let d := j - k
    have hj : j = k + d := by dsimp [d]; omega
    have hd : d * s ≤ d * t := Nat.mul_le_mul_left d hst
    calc
      q + e + k * t ≤ j * s + k * t := Nat.add_le_add_right hs _
      _ = k * s + (d * s + k * t) := by rw [hj, Nat.add_mul]; omega
      _ ≤ k * s + (d * t + k * t) :=
        Nat.add_le_add_left (Nat.add_le_add_right hd _) _
      _ = k * s + j * t := by rw [hj, Nat.add_mul]; omega
  · have hts : t ≤ s := by omega
    calc
      q + e + k * t ≤ j * t + k * s :=
        Nat.add_le_add ht (Nat.mul_le_mul_left k hts)
      _ = k * s + j * t := Nat.add_comm _ _

/-- Each odd component requires at least one boundary edge whenever the two parities agree. -/
theorem paritySumLeBoundary {A : Type} (components : List A) (weight boundary : A → Nat)
    (parity : ∀ c ∈ components, weight c % 2 = boundary c % 2) :
    sumOn components (fun c => weight c % 2) ≤ sumOn components boundary := by
  induction components with
  | nil => exact Nat.le_refl 0
  | cons c components ih =>
    have hc : weight c % 2 ≤ boundary c := by
      rw [parity c (by simp)]
      exact Nat.mod_le (boundary c) 2
    exact Nat.add_le_add hc (ih (fun x hx => parity x (List.mem_cons_of_mem c hx)))

/-- A shared component parity bounds the same odd-component count on both shores. -/
theorem oddComponentBounds {A : Type} (components : List A)
    (weight sBoundary tBoundary : A → Nat)
    (hS : ∀ c ∈ components, weight c % 2 = sBoundary c % 2)
    (hT : ∀ c ∈ components, weight c % 2 = tBoundary c % 2) :
    sumOn components (fun c => weight c % 2) ≤ sumOn components sBoundary ∧
    sumOn components (fun c => weight c % 2) ≤ sumOn components tBoundary :=
  ⟨paritySumLeBoundary components weight sBoundary hS,
   paritySumLeBoundary components weight tBoundary hT⟩

/-- Apply both component bounds after accounting for edges directly joining the shores. -/
theorem regularCutOfComponents {A : Type} (components : List A)
    (weight sBoundary tBoundary : A → Nat) {e k j s t : Nat} (hk : k ≤ j)
    (hS : ∀ c ∈ components, weight c % 2 = sBoundary c % 2)
    (hT : ∀ c ∈ components, weight c % 2 = tBoundary c % 2)
    (sumS : sumOn components sBoundary + e ≤ j * s)
    (sumT : sumOn components tBoundary + e ≤ j * t) :
    sumOn components (fun c => weight c % 2) + e + k * t ≤ k * s + j * t := by
  obtain ⟨hs, ht⟩ := oddComponentBounds components weight sBoundary tBoundary hS hT
  exact regularCutTotal hk (Nat.le_trans (Nat.add_le_add_right hs e) sumS)
    (Nat.le_trans (Nat.add_le_add_right ht e) sumT)

end Ramsey552.RegularCutTotal
