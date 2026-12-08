import PrimePathEvenClassification
import PrimePathEvenWords

/-! Uniqueness for both exponent parities in the prime-path problem. -/

namespace PrimePathAllExponentUniqueness

open BranchPathGain BranchMultiplierInterval PrimePathBarrier PrimePathCyclotomic
open PrimePathClassification PrimePathTerminalReconstruction PrimePathWordUnique

private theorem last_prime {p : Nat} {ss : List Step} (h : AllVertices NoProperDivisor p ss) :
    NoProperDivisor (endpoint p ss) := by
  induction ss generalizing p with
  | nil => exact h
  | cons s ss ih => exact ih h.2

/-- The Euler identity fixes the ordered multiplier list and the complete
vertex list for every admissible exponent q ≥ 2. -/
theorem unique_paths {L q : Nat} (hL : 0 < L) (hq : 2 ≤ q)
    {xs ys : List Step}
    (gx : AllVertices NoProperDivisor (2*2^L-1) xs)
    (gy : AllVertices NoProperDivisor (2*2^L-1) ys)
    (hx : Matches (2^L) q xs) (hy : Matches (2^L) q ys) :
    xs.map factor = ys.map factor ∧
    vertices (2*2^L-1) xs = vertices (2*2^L-1) ys := by
  by_cases even : q%2=0
  · have cases := (PrimePathEvenClassification.even_classified hL hq even).mp ⟨xs,gx,hx⟩
    rcases cases with ⟨rfl,rfl|rfl⟩
    · obtain ⟨xw,xv⟩ := PrimePathEvenWords.four xs gx hx
      obtain ⟨yw,yv⟩ := PrimePathEvenWords.four ys gy hy
      exact ⟨xw.trans yw.symm,xv.trans yv.symm⟩
    · obtain ⟨xw,xv⟩ := PrimePathEvenWords.eight xs gx hx
      obtain ⟨yw,yv⟩ := PrimePathEvenWords.eight ys gy hy
      exact ⟨xw.trans yw.symm,xv.trans yv.symm⟩
  · exact unique_lists hL (by omega) (by omega) (last_prime gx) (last_prime gy) hx hy

/-- W154's even binary scale has the same unique parameter triple when the
oddness assumption on q is removed. -/
theorem binary_scale {t j q : Nat} (ht : 0 < t) (hq : 2 ≤ q) :
    Realized (2^t*q^j) q ↔ t=1 ∧ j=0 ∧ q=3 := by
  have two : 2 ≤ 2^t := Nat.pow_le_pow_right (n:=2) (by decide) ht
  have pos : 1 ≤ q^j := Nat.pow_pos (by omega)
  have mul := Nat.mul_le_mul_left (2^t) pos
  simp only [Nat.mul_one] at mul
  constructor
  · intro h
    have cases := (PrimePathEvenClassification.all_classified (by omega) hq).mp h
    have eqn : q=3 := by omega
    exact (even_binary_prime_power ht (by omega) (by omega)).mp h
  · rintro ⟨rfl,rfl,rfl⟩
    exact (even_binary_prime_power (by decide : 0 < 1) (by decide : 3 ≤ 3) (by decide)).mpr
      ⟨rfl,rfl,rfl⟩

end PrimePathAllExponentUniqueness
