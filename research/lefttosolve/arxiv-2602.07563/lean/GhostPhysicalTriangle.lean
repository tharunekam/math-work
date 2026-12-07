import GhostRegisteredLimit
import GhostTriangle

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators

namespace WastlundGhostPhysicalTriangle

open WastlundExponentialBoard WastlundGhostZeroEndpoint
open WastlundGhostBoardLimit WastlundGhostBoardMatchingLimit WastlundGhostSwitch
open WastlundGhostRegisteredLimit

def coefficient (m n i d : ℕ) (z : ℂ) : ℂ :=
  ∫ a, cubeSum d (recordedCubes (family (R:=Fin m) i (univ : Set (Fin n))) z d) a ∂boardLaw m n

/-- The actual finite-volume full-matching coefficients filling the R1 array. -/
def F (k m n : ℕ) (z : ℂ) (i d : ℕ) : ℂ := coefficient m (n-k+i) i d z

def registeredIntegralValue (k m n : ℕ) (z : ℂ) : ℂ :=
  ∫ a : Fin m → Fin n → ℝ in {a | ∀ i j, 0 ≤ a i j},
    Complex.exp (z*(minCost k m n a:ℂ)-((∑ i,∑ j,a i j:ℝ):ℂ))

theorem minCost_zero (m n : ℕ) (a : Fin m → Fin n → ℝ) : minCost 0 m n a = 0 := by
  have he : {v : ℝ | ∃ (r : Fin 0 ↪ Fin m) (c : Fin 0 ↪ Fin n), v=∑ i, a (r i) (c i)} =
      {0} := by
    ext v
    constructor
    · rintro ⟨r,c,h⟩
      simpa using h
    · rintro rfl
      exact ⟨Fin.castLEEmb (Nat.zero_le m),Fin.castLEEmb (Nat.zero_le n),by simp⟩
  rw [minCost,he,csInf_singleton]

theorem base (k m n : ℕ) (z : ℂ) : F k m n z 0 0=1 := by
  letI : IsProbabilityMeasure (expMeasure (1:ℝ)) := isProbabilityMeasure_expMeasure zero_lt_one
  unfold F coefficient
  rw [coefficient_eq (Nat.zero_le _) (Nat.zero_le _) z,
    registeredIntegral _ _ (minCost 0 _ _) z]
  simp [minCost_zero]

theorem terminal {k m n : ℕ} (hm : k ≤ m) (hn : k ≤ n) (z : ℂ) :
    F k m n z k 0 = registeredIntegralValue k m n z := by
  unfold F
  rw [Nat.sub_add_cancel hn]
  exact coefficient_eq hm hn z

/-- The remaining physical identities are on one fixed, concretely defined
family of full volume coefficients. The base and registered endpoint are proved. -/
theorem assemble {k m n : ℕ} (hm : k ≤ m) (hn : k ≤ n) (z : ℂ) (A : ℕ → ℕ → ℂ)
    (zero : ∀ i : ℕ, 1 ≤ i → i ≤ k → F k m n z i 0 = A i 0)
    (top : ∀ i : ℕ, 1 ≤ i → i ≤ k → A i i=0)
    (race : ∀ i : ℕ, 1 ≤ i → i ≤ k → ∀ t : ℕ, 0 < t → t ≤ i →
      ((m-i+t : ℕ):ℂ)*F k m n z i t = A i (t-1)+((m-i+t : ℕ):ℂ)*A i t)
    (edge : ∀ i : ℕ, 1 ≤ i → i ≤ k → ∀ t : ℕ, t < i →
      ((n-k+i : ℕ):ℂ)*A i t = ((n-k+i : ℕ):ℂ)*F k m n z (i-1) t +
      ((t+1 : ℕ):ℂ)*z*F k m n z i (t+1)) :
    ∃ L : ℕ → ℕ → ℂ, L 0 0=1 ∧
      (∀ i : ℕ, 1 ≤ i → i ≤ k → ∀ j : ℕ, j < i →
        (((m-j : ℕ):ℂ)*((n-k+i : ℕ):ℂ)-((i-j : ℕ):ℂ)*z)*L i j =
          ((n-k+i : ℕ):ℂ)*L (i-1) j +
            if j=0 then 0 else ((i-j+1 : ℕ):ℂ)*((m-j : ℕ):ℂ)*z*L i (j-1) +
              ((m-j : ℕ):ℂ)*((n-k+i : ℕ):ℂ)*L (i-1) (j-1)) ∧
      (∀ i : ℕ, 1 ≤ i → i ≤ k →
        ((n-k+i : ℕ):ℂ)*L i i=z*L i (i-1)+((n-k+i : ℕ):ℂ)*L (i-1) (i-1)) ∧
      L k k=registeredIntegralValue k m n z := by
  obtain ⟨L,h₀,hr,hd,he⟩ := WastlundGhostTriangle.assemble k m n hm z (F k m n z) A
    (base k m n z) zero top race edge
  exact ⟨L,h₀,hr,hd,he.trans (terminal hm hn z)⟩

end WastlundGhostPhysicalTriangle
