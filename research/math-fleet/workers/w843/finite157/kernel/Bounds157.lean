import FormalConjectures.ErdosProblems.«687»
import Spec157

/-! Canonical endpoint conversion for the width-476 even-normalized cover problem. -/

namespace Fleet687.Bounds157

abbrev spec := Fleet687.Exact157.spec
abbrev primes := spec.primes
abbrev CoversFromPrimes := Fleet687.Weighted.CoversFromPrimes spec
abbrev BlockedFromPrimes := Fleet687.Weighted.BlockedFromPrimes spec

set_option maxRecDepth 100000
set_option maxHeartbeats 20000000

def flipAssignment (a : Nat → Nat) (p : Nat) : Nat := 477 - (a p % p)

private theorem flipTable : ∀ p ∈ primes, ∀ n ∈ List.range 477,
    (477 - n) % p = (477 - (n % p)) % p := by decide +kernel

theorem coversFromPrimes_flip (a : Nat → Nat) (cover : CoversFromPrimes a) :
    CoversFromPrimes (flipAssignment a) := by
  intro m lower upper
  change m ≤ 476 at upper
  let n := 477 - m
  have n1 : 1 ≤ n := by dsimp [n]; omega
  have n132 : n ≤ 476 := by dsimp [n]; omega
  obtain ⟨p, hp, hit⟩ := cover n n1 n132
  refine ⟨p, hp, ?_⟩
  have hn : 477 - n = m := by dsimp [n]; omega
  have transfer := flipTable p hp n (List.mem_range.mpr (by omega))
  rw [hn, hit] at transfer
  exact transfer

/-- Reflection of the 476 sites exchanges the two possible parity classes. -/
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
    change (477 - a 2 % 2) % 2 = 0
    rw [one]


def residue : Nat → Nat
  | 2 => 1
  | 3 => 1
  | 5 => 3
  | 7 => 2
  | 11 => 1
  | 13 => 11
  | 17 => 13
  | 19 => 2
  | 23 => 11
  | 29 => 4
  | 31 => 22
  | 37 => 26
  | 41 => 22
  | 43 => 32
  | 47 => 11
  | 53 => 1
  | 59 => 17
  | 61 => 28
  | 67 => 42
  | 71 => 20
  | 73 => 61
  | 79 => 66
  | 83 => 81
  | 89 => 4
  | 97 => 28
  | 101 => 14
  | 103 => 36
  | 107 => 33
  | 109 => 96
  | 113 => 74
  | 127 => 6
  | 131 => 121
  | 137 => 110
  | 139 => 48
  | 149 => 92
  | 151 => 90
  | 157 => 60
  | _ => 0


theorem integer_cover : ∀ m : Nat, 1 ≤ m → m ≤ 475 →
    ∃ p ∈ primes, m % p = residue p % p := by
  have checked : ∀ m ∈ List.range 476, 1 ≤ m →
      ∃ p ∈ primes, m % p = residue p % p := by decide +kernel
  intro m positive bounded
  exact checked m (List.mem_range.mpr (by omega)) positive

theorem cover_lower : Green46.IsCoveredByResidues 157 475 := by
  have prime_list : ∀ p ∈ primes, p ≤ 157 ∧ p.Prime := by decide +kernel
  refine ⟨residue, ?_⟩
  intro m hm
  obtain ⟨lo, hi⟩ := Finset.mem_Icc.mp hm
  obtain ⟨p, hp, hit⟩ := integer_cover m lo hi
  exact ⟨p, (prime_list p hp).1, (prime_list p hp).2, hit⟩

theorem not_cover_upper (even : BlockedFromPrimes [(2,0)]) : ¬ Green46.IsCoveredByResidues 157 476 := by
  have complete : ∀ p : Fin 158, p.val.Prime → p.val ∈ primes := by decide +kernel
  rintro ⟨a, whole⟩
  apply no_cover_of_even_profile even
  refine ⟨a, ?_⟩
  intro m lo hi
  obtain ⟨p, limit, hp, hit⟩ := whole m (Finset.mem_Icc.mpr ⟨lo, hi⟩)
  exact ⟨p, complete ⟨p, by omega⟩ hp, hit⟩

theorem cover_iff (even : BlockedFromPrimes [(2,0)]) (n : ℕ) : Green46.IsCoveredByResidues 157 n ↔ n ≤ 475 := by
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

theorem exact_of_even (even : BlockedFromPrimes [(2,0)]) {x : ℕ} (lo : 157 ≤ x) (hi : x ≤ 162) :
    Erdos687.Y x = 475 := by
  have gap : ∀ p : Fin 163, p.val.Prime → p.val ≤ 157 := by decide +kernel
  have equivalent (n : ℕ) :
      Green46.IsCoveredByResidues x n ↔ Green46.IsCoveredByResidues 157 n := by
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
  exact IsGreatest.csSup_eq ⟨(equivalent 475).mpr cover_lower, fun n hn =>
    (cover_iff even n).mp ((equivalent n).mp hn)⟩

#print axioms coversFromPrimes_flip
#print axioms no_cover_of_even_profile
#print axioms integer_cover
#print axioms cover_lower
#print axioms not_cover_upper
#print axioms cover_iff
#print axioms exact_of_even

end Fleet687.Bounds157
