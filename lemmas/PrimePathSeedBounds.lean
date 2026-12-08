import PrimePathBound
import PrimePathExamples

namespace PrimePathSeedBounds

open BranchPathGain BranchPathTail PrimePathBarrier PrimePathExamples

/-- The first composite on the minimal trajectory bounds the Euler product
of all prime paths from this start, without a restriction on their lengths. -/
theorem prime_path_cap {p : Nat} (hp : PrimeVertex p) (hodd : 2 < p) :
    ∃ k, 0 < k ∧ k ≤ p - 1 ∧ ¬ PrimeVertex (2 ^ k * (p - 1) + 1) ∧
      (∀ i < k, PrimeVertex (2 ^ i * (p - 1) + 1)) ∧
      ∀ ss : List Step, AllVertices PrimeVertex p ss →
        eulerNumerator p ss * (2 ^ k * (p - 1) + 1) <
          eulerDenominator p ss * (2 ^ k * (p + 1)) := by
  obtain ⟨k,hk,hle,hbad,hprior⟩ := first_composite hp hodd
  exact ⟨k,hk,hle,hbad,hprior,fun ss h => PrimePathBound.euler_lt_at_forbidden ss (by omega) h hbad⟩

private theorem certified_divisor_cap {p k d : Nat} (hp : 1 < p) (hd : 1 < d)
    (hlt : d < 2 ^ k * (p - 1) + 1) (hdvd : d ∣ 2 ^ k * (p - 1) + 1)
    (ss : List Step) (hall : AllVertices PrimeVertex p ss) :
    eulerNumerator p ss * (2 ^ k * (p - 1) + 1) <
      eulerDenominator p ss * (2 ^ k * (p + 1)) := by
  apply PrimePathBound.euler_lt_at_forbidden ss hp hall
  intro h
  have := h.2 d hdvd
  omega

/-- Numerator and denominator of a strict cap for each of the seven forced
ordinary primes in the Witeg finite-abundance branch. Each row applies to
one path, independently of what other paths occur. -/
theorem seven_seed_caps {p A B : Nat}
    (row : (p,A,B) ∈ ([(3,16,9),(5,4,3),(7,32,25),(19,32,29),
      (31,128,121),(223,448,445),(607,2432,2425)] : List (Nat × Nat × Nat)))
    (ss : List Step) (hall : AllVertices PrimeVertex p ss) :
    eulerNumerator p ss * B < eulerDenominator p ss * A := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at row
  rcases row with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · have h := certified_divisor_cap (p := 3) (k := 2) (d := 3) (by decide) (by decide) (by decide) (by decide) ss hall
    change eulerNumerator 3 ss * 9 < eulerDenominator 3 ss * 16 at h
    omega
  · have h := certified_divisor_cap (p := 5) (k := 1) (d := 3) (by decide) (by decide) (by decide) (by decide) ss hall
    change eulerNumerator 5 ss * 9 < eulerDenominator 5 ss * 12 at h
    omega
  · have h := certified_divisor_cap (p := 7) (k := 2) (d := 5) (by decide) (by decide) (by decide) (by decide) ss hall
    change eulerNumerator 7 ss * 25 < eulerDenominator 7 ss * 32 at h
    omega
  · have h := certified_divisor_cap (p := 19) (k := 3) (d := 5) (by decide) (by decide) (by decide) (by decide) ss hall
    change eulerNumerator 19 ss * 145 < eulerDenominator 19 ss * 160 at h
    omega
  · have h := certified_divisor_cap (p := 31) (k := 2) (d := 11) (by decide) (by decide) (by decide) (by decide) ss hall
    change eulerNumerator 31 ss * 121 < eulerDenominator 31 ss * 128 at h
    omega
  · have h := certified_divisor_cap (p := 223) (k := 1) (d := 5) (by decide) (by decide) (by decide) (by decide) ss hall
    change eulerNumerator 223 ss * 445 < eulerDenominator 223 ss * 448 at h
    omega
  · have h := certified_divisor_cap (p := 607) (k := 2) (d := 5) (by decide) (by decide) (by decide) (by decide) ss hall
    change eulerNumerator 607 ss * 2425 < eulerDenominator 607 ss * 2432 at h
    omega

end PrimePathSeedBounds
