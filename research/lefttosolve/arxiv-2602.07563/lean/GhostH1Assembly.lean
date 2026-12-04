import GhostColumnStage
import GhostStageCoefficients

noncomputable section
namespace WastlundGhostH1Assembly
open WastlundGhostPhysicalTriangle WastlundGhostColumnAssembly WastlundGhostStageCoefficients

/-- Definitionally the catalog’s integral of the minimum matching cost. -/
abbrev momentGF := registeredIntegralValue

/-- Literal H1 of proposed reduction #172896, blob 2179c94aa0dc5e15c9e902b785911eceafad4a45. -/
def H1 : Prop :=
  ∀ k m n : ℕ, 2 ≤ k → k ≤ m → k ≤ n →
    ∀ z : ℂ, ‖z‖ < ((m : ℝ) * n) / k →
      ∃ L : ℕ → ℕ → ℂ,
        L 0 0 = 1 ∧
        (∀ i : ℕ, 1 ≤ i → i ≤ k → ∀ j : ℕ, j < i →
          (((m - j : ℕ) : ℂ) * ((n - k + i : ℕ) : ℂ) - ((i - j : ℕ) : ℂ) * z) * L i j =
            ((n - k + i : ℕ) : ℂ) * L (i - 1) j +
              if j = 0 then 0
              else ((i - j + 1 : ℕ) : ℂ) * ((m - j : ℕ) : ℂ) * z * L i (j - 1) +
                ((m - j : ℕ) : ℂ) * ((n - k + i : ℕ) : ℂ) * L (i - 1) (j - 1)) ∧
        (∀ i : ℕ, 1 ≤ i → i ≤ k →
          ((n - k + i : ℕ) : ℂ) * L i i =
            z * L i (i - 1) + ((n - k + i : ℕ) : ℂ) * L (i - 1) (i - 1)) ∧
        L k k = momentGF k m n z

/-- Only the full positive-rate partition remains at this interface. Both
rate-zero limits and the marked-column and endpoint identities are proved. -/
def rateLaw : Prop :=
  ∀ k m n : ℕ, 2 ≤ k → k ≤ m → k ≤ n → ∀ z : ℂ, ‖z‖ < ((m:ℝ)*n)/k →
    ∀ j d : ℕ, j+1 ≤ k → d ≤ j → atRate m (n-k+j) j d z

theorem fromRates (physical : rateLaw) : H1 := by
  intro k m n hk hm hn z hz
  apply WastlundGhostPhysicalTriangle.assemble hm hn z (A k m n z)
  · exact fun i hi hik => WastlundGhostColumnAssembly.zero hm hi hik z
  · intro i hi hik
    cases i with
    | zero => omega
    | succ j => exact WastlundGhostColumnAssembly.top k m n j z
  · intro i hi hik t ht hti
    cases i with
    | zero => omega
    | succ j =>
      cases t with
      | zero => omega
      | succ d =>
        exact toCoefficient hik hm hn z hz (physical k m n hk hm hn z hz j d hik (by omega))
  · exact fun i hi hik t _ => WastlundGhostColumnStage.edge hm hn z hz i hi hik t

end WastlundGhostH1Assembly
