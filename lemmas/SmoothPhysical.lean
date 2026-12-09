import ResidualWindowApplication
import MixedSmoothSeeds
import SmoothFourIndices
import SmoothRoughPartition

namespace SmoothPhysical

open MixedResidual

/-- The small-prime part is squarefree. Among the four possible primes, only
2657 and 2659 can occur together in the necessary conditions below. -/
theorem avoids {n m : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (only : Supported n)
    (binary : padicValNat 2 n = 2*m) (om : Odd m) : SmoothFourIndices.Avoids m := by
  have hb := (Nat.factorization_def n Nat.prime_two).trans binary
  obtain ⟨sq2657,mixed,sq3761⟩ := BinaryResidualMultiplicities.exclusions h only binary om
  intro b member
  simp only [SmoothFourIndices.obstructions, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact forbid_9 h only hb om
  · exact sq2657
  · exact square_2659 h only hb om
  · exact sq3761
  · exact BinaryResidualTripleExclusions.excludes_7971_of_support
      (S := IsExceptional) h only hb om (by decide)
  · exact forbid_7977 h only hb om
  · exact BinaryResidualTripleExclusions.excludes_11283_of_support
      (S := IsExceptional) h only hb om (by decide)
  · exact mixed
  · exact forbid_10000499 h only hb om

/-- This applies to every smooth divisor, even when the rest of m is large. -/
theorem smooth_divisor {n m d : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (only : Supported n)
    (binary : padicValNat 2 n = 2*m) (om : Odd m) (hd : d ∣ m)
    (smooth : ∀ q : ℕ, q.Prime → q ∣ d → q ≤ 4096) :
    d ∈ ([1,3,2657,2659,3761,2657*2659] : List ℕ) := by
  refine SmoothFourIndices.smooth_cases ?_ smooth ?_
  · intro r hr rd bound
    exact ResidualWindowApplication.prime_divisors_through_4096 h only binary om hr (rd.trans hd) bound
  · intro b mem bad
    exact avoids h only binary om b mem (bad.trans hd)

/-- There are six possibilities for the entire part of m supported on primes
through 4096. The remaining factor is coprime and has no prime at most 4096. -/
theorem factorization {n m : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (only : Supported n)
    (binary : padicValNat 2 n = 2*m) (om : Odd m) :
    ∃ s t : ℕ, m = s*t ∧ s.Coprime t ∧ s ∈ ([1,3,2657,2659,3761,2657*2659] : List ℕ) ∧
      (∀ q : ℕ, q.Prime → q ∣ t → 4096 < q) := by
  have nz : m ≠ 0 := by obtain ⟨u,hu⟩ := om; omega
  obtain ⟨s,t,eqn,cop,low,high⟩ := SmoothRoughPartition.partition m 4096 nz
  exact ⟨s,t,eqn,cop,smooth_divisor h only binary om ⟨t,eqn⟩ low,high⟩

/-- A smooth half-exponent gives one of six explicit binary valuations. -/
theorem smooth_valuations {n m : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (only : Supported n)
    (binary : padicValNat 2 n = 2*m) (om : Odd m)
    (smooth : ∀ r : ℕ, r.Prime → r ∣ m → r ≤ 4096) :
    padicValNat 2 n ∈ ([2,6,5314,5318,7522,14129926] : List ℕ) := by
  have cases := smooth_divisor h only binary om (dvd_refl m) smooth
  simp only [List.mem_cons, List.not_mem_nil, or_false] at cases
  rw [binary]
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- Below the first possible large prime, only five binary valuations survive. -/
theorem first_window {n m : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (only : Supported n)
    (binary : padicValNat 2 n = 2*m) (om : Odd m) :
    padicValNat 2 n ∈ ([2,6,5314,5318,7522] : List ℕ) ∨ 8198 ≤ padicValNat 2 n := by
  by_cases high : 8198 ≤ padicValNat 2 n
  · exact Or.inr high
  left
  have positive : 0 < m := by obtain ⟨u, hu⟩ := om; omega
  have smooth : ∀ r : ℕ, r.Prime → r ∣ m → r ≤ 4096 := by
    intro r hp hd
    have upper := Nat.le_of_dvd positive hd
    by_contra! large
    have last : r = 4097 ∨ r = 4098 := by omega
    rcases last with rfl | rfl
    · have e := (Nat.dvd_prime hp).mp (show 17 ∣ 4097 from ⟨241,rfl⟩)
      omega
    · have e := (Nat.dvd_prime hp).mp (show 2 ∣ 4098 from ⟨2049,rfl⟩)
      omega
  have vals := smooth_valuations h only binary om smooth
  simp only [List.mem_cons, List.not_mem_nil, or_false] at vals ⊢
  omega

end SmoothPhysical
