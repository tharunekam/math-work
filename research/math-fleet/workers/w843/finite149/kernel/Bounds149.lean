import FormalConjectures.ErdosProblems.«687»
import Spec149

/-! Canonical endpoint conversion for the width-432 even-normalized cover problem. -/

namespace Fleet687.Bounds149

abbrev spec := Fleet687.Exact149.spec
abbrev primes := spec.primes
abbrev CoversFromPrimes := Fleet687.Weighted.CoversFromPrimes spec
abbrev BlockedFromPrimes := Fleet687.Weighted.BlockedFromPrimes spec

set_option maxRecDepth 100000
set_option maxHeartbeats 20000000

def flipAssignment (a : Nat → Nat) (p : Nat) : Nat := 433 - (a p % p)

private theorem flipTable : ∀ p ∈ primes, ∀ n ∈ List.range 433,
    (433 - n) % p = (433 - (n % p)) % p := by decide +kernel

theorem coversFromPrimes_flip (a : Nat → Nat) (cover : CoversFromPrimes a) :
    CoversFromPrimes (flipAssignment a) := by
  intro m lower upper
  change m ≤ 432 at upper
  let n := 433 - m
  have n1 : 1 ≤ n := by dsimp [n]; omega
  have n132 : n ≤ 432 := by dsimp [n]; omega
  obtain ⟨p, hp, hit⟩ := cover n n1 n132
  refine ⟨p, hp, ?_⟩
  have hn : 433 - n = m := by dsimp [n]; omega
  have transfer := flipTable p hp n (List.mem_range.mpr (by omega))
  rw [hn, hit] at transfer
  exact transfer

/-- Reflection of the 432 sites exchanges the two possible parity classes. -/
theorem no_cover_of_even_profile (zero : BlockedFromPrimes [(2,0)]) :
    ¬ ∃ a : Nat → Nat, CoversFromPrimes a := by
  rintro ⟨a, cover⟩
  have small : a 2 % 2 < 2 := Nat.mod_lt _ (by decide)
  by_cases e : a 2 % 2 = 0
  · apply zero a ?_ cover
    intro z hz
    have h : z = (2,0) := by simpa using hz
    subst z
    exact e
  · have one : a 2 % 2 = 1 := by omega
    apply zero (flipAssignment a) ?_ (coversFromPrimes_flip a cover)
    intro z hz
    have h : z = (2,0) := by simpa using hz
    subst z
    change (433 - a 2 % 2) % 2 = 0
    rw [one]


def residue : Nat → Nat
  | 2 => 1
  | 3 => 2
  | 5 => 1
  | 7 => 3
  | 11 => 1
  | 13 => 8
  | 17 => 1
  | 19 => 16
  | 23 => 10
  | 29 => 6
  | 31 => 22
  | 37 => 14
  | 41 => 1
  | 43 => 27
  | 47 => 40
  | 53 => 15
  | 59 => 28
  | 61 => 30
  | 67 => 51
  | 71 => 45
  | 73 => 56
  | 79 => 14
  | 83 => 48
  | 89 => 72
  | 97 => 4
  | 101 => 31
  | 103 => 81
  | 107 => 97
  | 109 => 82
  | 113 => 1
  | 127 => 58
  | 131 => 90
  | 137 => 18
  | 139 => 3
  | 149 => 11
  | _ => 0

theorem integer_cover : ∀ m : Nat, 1 ≤ m → m ≤ 431 →
    ∃ p ∈ primes, m % p = residue p % p := by
  have checked : ∀ m ∈ List.range 432, 1 ≤ m →
      ∃ p ∈ primes, m % p = residue p % p := by decide +kernel
  intro m positive bounded
  exact checked m (List.mem_range.mpr (by omega)) positive

theorem cover_lower : Green46.IsCoveredByResidues 149 431 := by
  have prime_list : ∀ p ∈ primes, p ≤ 149 ∧ p.Prime := by decide +kernel
  refine ⟨residue, ?_⟩
  intro m hm
  obtain ⟨lo, hi⟩ := Finset.mem_Icc.mp hm
  obtain ⟨p, hp, hit⟩ := integer_cover m lo hi
  exact ⟨p, (prime_list p hp).1, (prime_list p hp).2, hit⟩

theorem not_cover_upper (even : BlockedFromPrimes [(2,0)]) : ¬ Green46.IsCoveredByResidues 149 432 := by
  have complete : ∀ p : Fin 150, p.val.Prime → p.val ∈ primes := by decide +kernel
  rintro ⟨a, whole⟩
  apply no_cover_of_even_profile even
  refine ⟨a, ?_⟩
  intro m lo hi
  obtain ⟨p, limit, hp, hit⟩ := whole m (Finset.mem_Icc.mpr ⟨lo, hi⟩)
  exact ⟨p, complete ⟨p, by omega⟩ hp, hit⟩

theorem cover_iff (even : BlockedFromPrimes [(2,0)]) (n : ℕ) : Green46.IsCoveredByResidues 149 n ↔ n ≤ 431 := by
  constructor
  · rintro ⟨a, whole⟩
    by_contra large
    apply not_cover_upper even
    refine ⟨a, fun m hm => whole m ?_⟩
    obtain ⟨lo, hi⟩ := Finset.mem_Icc.mp hm
    exact Finset.mem_Icc.mpr ⟨lo, by omega⟩
  · intro short
    obtain ⟨a, whole⟩ := cover_lower
    refine ⟨a, fun m hm => whole m ?_⟩
    obtain ⟨lo, hi⟩ := Finset.mem_Icc.mp hm
    exact Finset.mem_Icc.mpr ⟨lo, hi.trans short⟩

theorem exact_of_even (even : BlockedFromPrimes [(2,0)]) {x : ℕ} (lo : 149 ≤ x) (hi : x ≤ 150) :
    Erdos687.Y x = 431 := by
  have gap : ∀ p : Fin 151, p.val.Prime → p.val ≤ 149 := by decide +kernel
  have equivalent (n : ℕ) :
      Green46.IsCoveredByResidues x n ↔ Green46.IsCoveredByResidues 149 n := by
    constructor
    · rintro ⟨a, whole⟩
      refine ⟨a, fun m hm => ?_⟩
      obtain ⟨p, lim, hp, hit⟩ := whole m hm
      exact ⟨p, gap ⟨p, by omega⟩ hp, hp, hit⟩
    · rintro ⟨a, whole⟩
      refine ⟨a, fun m hm => ?_⟩
      obtain ⟨p, lim, hp, hit⟩ := whole m hm
      exact ⟨p, lim.trans lo, hp, hit⟩
  rw [Erdos687.Y]
  exact IsGreatest.csSup_eq ⟨(equivalent 431).mpr cover_lower, fun n hn =>
    (cover_iff even n).mp ((equivalent n).mp hn)⟩

#print axioms coversFromPrimes_flip
#print axioms no_cover_of_even_profile
#print axioms integer_cover
#print axioms cover_lower
#print axioms not_cover_upper
#print axioms cover_iff
#print axioms exact_of_even

end Fleet687.Bounds149
