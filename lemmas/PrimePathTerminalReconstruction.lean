import PrimePathBinaryFactors
import PrimePathCyclotomic
import PrimePathOddQuotient
import PrimePathTerminalBalance
import PrimePathWordUnique

/-! Terminal reconstruction for the cyclotomic Euler identity with arbitrary even edge
multipliers. Only the last vertex needs the prime-divisor hypothesis. -/

namespace PrimePathTerminalReconstruction

open BranchPathGain BranchPathTail BranchMultiplierInterval
open PrimePathBarrier PrimePathCyclotomic PrimePathTerminalBalance PrimePathOddQuotient

/-- The unreduced Euler product on this particular path equals the target ratio. -/
def Matches (X q : Nat) (ss : List Step) : Prop :=
  eulerNumerator (2*X-1) ss * (X^q+1) =
    eulerDenominator (2*X-1) ss * ((X+1)*X^(q-1))

private theorem large_scale (L : Nat) (hL : 0 < L) : 1 < 2^L := by
  have bound := Nat.pow_le_pow_right (n := 2) (by decide) hL
  simp only [Nat.pow_one] at bound
  omega

/-- For a prime terminal vertex, two integer quantities completely characterize
the Euler identity: the endpoint and the product of all edge multipliers. -/
theorem realizes_iff {L q : Nat} (hL : 0 < L) (hq : 3 ≤ q) (odd : q%2=1)
    (ss : List Step) (hp : NoProperDivisor (endpoint (2*2^L-1) ss)) :
    Matches (2^L) q ss ↔
      endpoint (2*2^L-1) ss = ((2^L)^q+1)/(2^L+1) ∧
      2 * total ss = (2^L)^(q-2) := by
  let X := 2^L
  let v := endpoint (2*X-1) ss
  have hx : 1 < X := large_scale L hL
  have hv : 0 < v := endpoint_positive ss (by omega : 0 < 2*X-1)
  obtain ⟨A, prod, large, parity⟩ := exists_odd_factor L q hL hq odd
  change (X+1)*A = X^q+1 at prod
  have quotient_eq : (X^q+1)/(X+1) = A := by
    rw [← prod, Nat.mul_comm (X+1) A]
    exact Nat.mul_div_cancel A (Nat.succ_pos X)
  change Matches X q ss ↔ v=(X^q+1)/(X+1) ∧ 2*total ss = X^(q-2)
  rw [quotient_eq]
  have bal : Matches X q ss ↔ v*X^(q-2) = 2*total ss*A :=
    balance_iff ss hx hq prod
  rw [bal]
  constructor
  · intro h
    have dividesProduct : A ∣ v*X^(q-2) := ⟨2*total ss, h.trans (Nat.mul_comm _ _)⟩
    have divides : A ∣ v := cancel_level_power A v L (q-2) parity dividesProduct
    have bound := Nat.le_of_dvd hv divides
    have endpoint_eq : v = A := by
      have cannot : ¬ A < v := fun smaller => hp A large smaller divides
      omega
    refine ⟨endpoint_eq, ?_⟩
    rw [endpoint_eq, Nat.mul_comm (2*total ss) A] at h
    exact (Nat.eq_of_mul_eq_mul_left (by omega : 0 < A) h).symm
  · rintro ⟨ha, ht⟩
    rw [ha, ht, Nat.mul_comm]

/-- Every multiplier of a realizing path must be a power of two. -/
theorem power_word {L q : Nat} (hL : 0 < L) (hq : 3 ≤ q) (odd : q%2=1)
    {ss : List Step} (hp : NoProperDivisor (endpoint (2*2^L-1) ss))
    (he : Matches (2^L) q ss) : PrimePathWordUnique.PowerWord ss := by
  have ht := ((realizes_iff hL hq odd ss hp).mp he).2
  rw [← Nat.pow_mul] at ht
  apply PrimePathBinaryFactors.binary_factors (e := L*(q-2))
  exact ⟨2, ht.symm.trans (Nat.mul_comm _ _)⟩

/-- Regardless of length or the encoding of a step, two realizations have
identical ordered multiplier lists and identical vertex lists. -/
theorem unique_lists {L q : Nat} (hL : 0 < L) (hq : 3 ≤ q) (odd : q%2=1)
    {xs ys : List Step}
    (hx : NoProperDivisor (endpoint (2*2^L-1) xs))
    (hy : NoProperDivisor (endpoint (2*2^L-1) ys))
    (hex : Matches (2^L) q xs) (hey : Matches (2^L) q ys) :
    xs.map factor = ys.map factor ∧
      PrimePathWordUnique.vertices (2*2^L-1) xs =
      PrimePathWordUnique.vertices (2*2^L-1) ys := by
  have x := ((realizes_iff hL hq odd xs hx).mp hex).1
  have y := ((realizes_iff hL hq odd ys hy).mp hey).1
  have scale := large_scale L hL
  have w := PrimePathWordUnique.word_unique (by omega : 2 ≤ 2*2^L-1)
    (power_word hL hq odd hx hex) (power_word hL hq odd hy hey) (x.trans y.symm)
  exact ⟨w, PrimePathWordUnique.vertices_of_word_eq _ w⟩

end PrimePathTerminalReconstruction
