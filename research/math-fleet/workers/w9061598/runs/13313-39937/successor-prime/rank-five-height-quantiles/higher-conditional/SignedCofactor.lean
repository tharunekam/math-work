import Mathlib.Data.Nat.Basic
import Lean.Elab.Tactic.Omega

namespace E1052.SignedCofactor

/-- A binary shortfall of six forces the spare's successor to be zero modulo 64. -/
theorem spare_successor_dvd (p e charged : ℕ) (total : 3329 ≤ charged + e)
    (budget : charged ≤ 3323) (contribution : 2 ^ e ∣ p + 1) :
    64 ∣ p + 1 := by
  have h : 6 ≤ e := by omega
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le h
  subst e
  obtain ⟨w, hw⟩ := contribution
  refine ⟨2 ^ k * w, ?_⟩
  simpa [Nat.pow_add, Nat.mul_assoc] using hw

/-- Both possible signs and every product of a subset of the listed unused tips. -/
def signedProducts : List ℕ → List ℕ
  | [] => [1,63]
  | t :: ts =>
    let rest := signedProducts ts
    rest ++ rest.map (fun x => x * t % 64)

def excludes_small_roots (ts : List ℕ) : Bool :=
  (signedProducts ts).all fun d => decide (d * 3 % 64 ≠ 1 ∧ d * 15 % 64 ≠ 1)

/-- The low tip products in the first residual profile exclude both 4r−1 and 16r−1. -/
theorem first_profile : excludes_small_roots [61,63,63,63,59,63,63] = true := by
  decide

/-- The low tip products in the second residual profile exclude both 4r−1 and 16r−1. -/
theorem second_profile : excludes_small_roots [31,61,63,63,63,63,63,63,63] = true := by
  decide

end E1052.SignedCofactor
