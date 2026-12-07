import Mathlib

/-! Exact initial prime prefix for the 991 branch of the Erdős 1052 forest. -/

namespace E1052.Forest991

def fixedPrefix : Finset ℕ := {5, 11, 19, 23, 31, 37, 43, 73, 127, 383, 991, 1531}

def terminalPrimes : List ℕ := [1531, 991, 127, 73, 43, 23]

theorem known_membership {T : Finset ℕ}
    (h : T.filter (· ≤ 1531) = fixedPrefix) {q : ℕ} (hq : q ≤ 1531) :
    q ∈ T ↔ q ∈ fixedPrefix := by
  rw [← h]
  simp [hq]

theorem terminals_are_present {T : Finset ℕ}
    (h : T.filter (· ≤ 1531) = fixedPrefix) :
    ∀ q ∈ terminalPrimes, q ∈ T := by
  have small : ∀ q ∈ terminalPrimes, q ≤ 1531 ∧ q ∈ fixedPrefix := by decide
  intro q hq
  obtain ⟨le, mem⟩ := small q hq
  exact (known_membership h le).2 mem

theorem terminal_factorizations :
    1531 + 1 = 4 * 383 ∧ 991 + 1 = 32 * 31 ∧ 127 + 1 = 2^7 ∧
    73 + 1 = 2 * 37 ∧ 43 + 1 = 4 * 11 ∧ 23 + 1 = 8 * 3 := by decide

end E1052.Forest991
