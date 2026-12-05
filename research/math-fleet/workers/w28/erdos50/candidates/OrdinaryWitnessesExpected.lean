import Mathlib

def W28Expected : Prop :=
  (4 * Nat.totient 27874645 = 3 * 27874645 + 1) ∧
  (4 * Nat.totient 27874645 = 2^18 * 11 * 29) ∧
  (4 * Nat.totient 2330987557377365 = 3 * 2330987557377365 + 1) ∧
  (4 * Nat.totient 2330987557377365 = 2^36 * 11^2 * 29^2)
