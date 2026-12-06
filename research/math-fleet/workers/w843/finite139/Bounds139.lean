import FormalConjectures.ErdosProblems.«687»
import SevenSpec139

/-! Canonical endpoint conversion for the width-414 even-normalized cover problem. -/

namespace Fleet687.Bounds139

abbrev spec := Fleet687.AlignSeven139.spec
abbrev primes := spec.primes
abbrev CoversFromPrimes := Fleet687.Weighted.CoversFromPrimes spec
abbrev BlockedFromPrimes := Fleet687.Weighted.BlockedFromPrimes spec

set_option maxRecDepth 100000
set_option maxHeartbeats 20000000

def flipAssignment (a : Nat → Nat) (p : Nat) : Nat := 415 - (a p % p)

private theorem flipTable : ∀ p ∈ primes, ∀ n ∈ List.range 415,
    (415 - n) % p = (415 - (n % p)) % p := by decide +kernel

theorem coversFromPrimes_flip (a : Nat → Nat) (cover : CoversFromPrimes a) :
    CoversFromPrimes (flipAssignment a) := by
  intro m lower upper
  change m ≤ 414 at upper
  let n := 415 - m
  have n1 : 1 ≤ n := by dsimp [n]; omega
  have n132 : n ≤ 414 := by dsimp [n]; omega
  obtain ⟨p, hp, hit⟩ := cover n n1 n132
  refine ⟨p, hp, ?_⟩
  have hn : 415 - n = m := by dsimp [n]; omega
  have transfer := flipTable p hp n (List.mem_range.mpr (by omega))
  rw [hn, hit] at transfer
  exact transfer

/-- Reflection of the 414 sites exchanges the two possible parity classes. -/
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
    change (415 - a 2 % 2) % 2 = 0
    rw [one]


def residue : Nat → Nat
  | 2 => 1
  | 3 => 2
  | 5 => 2
  | 7 => 2
  | 11 => 10
  | 13 => 7
  | 17 => 9
  | 19 => 3
  | 23 => 17
  | 29 => 6
  | 31 => 24
  | 37 => 34
  | 41 => 7
  | 43 => 18
  | 47 => 19
  | 53 => 7
  | 59 => 36
  | 61 => 23
  | 67 => 3
  | 71 => 2
  | 73 => 68
  | 79 => 9
  | 83 => 78
  | 89 => 79
  | 97 => 9
  | 101 => 14
  | 103 => 28
  | 107 => 90
  | 109 => 9
  | 113 => 25
  | 127 => 4
  | 131 => 126
  | 137 => 96
  | 139 => 81
  | _ => 0

theorem integer_cover : ∀ m : Nat, 1 ≤ m → m ≤ 413 →
    ∃ p ∈ primes, m % p = residue p % p := by
  have checked : ∀ m ∈ List.range 414, 1 ≤ m →
      ∃ p ∈ primes, m % p = residue p % p := by decide +kernel
  intro m positive bounded
  exact checked m (List.mem_range.mpr (by omega)) positive

theorem cover_lower : Green46.IsCoveredByResidues 139 413 := by
  have prime_list : ∀ p ∈ primes, p ≤ 139 ∧ p.Prime := by decide +kernel
  refine ⟨residue, ?_⟩
  intro m hm
  obtain ⟨lo, hi⟩ := Finset.mem_Icc.mp hm
  obtain ⟨p, hp, hit⟩ := integer_cover m lo hi
  exact ⟨p, (prime_list p hp).1, (prime_list p hp).2, hit⟩

theorem not_cover_upper (even : BlockedFromPrimes [(2,0)]) : ¬ Green46.IsCoveredByResidues 139 414 := by
  have complete : ∀ p : Fin 140, p.val.Prime → p.val ∈ primes := by decide +kernel
  rintro ⟨a, whole⟩
  apply no_cover_of_even_profile even
  refine ⟨a, ?_⟩
  intro m lo hi
  obtain ⟨p, limit, hp, hit⟩ := whole m (Finset.mem_Icc.mpr ⟨lo, hi⟩)
  exact ⟨p, complete ⟨p, by omega⟩ hp, hit⟩

theorem cover_iff (even : BlockedFromPrimes [(2,0)]) (n : ℕ) : Green46.IsCoveredByResidues 139 n ↔ n ≤ 413 := by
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

theorem exact_of_even (even : BlockedFromPrimes [(2,0)]) {x : ℕ} (lo : 139 ≤ x) (hi : x ≤ 148) :
    Erdos687.Y x = 413 := by
  have gap : ∀ p : Fin 149, p.val.Prime → p.val ≤ 139 := by decide +kernel
  have equivalent (n : ℕ) :
      Green46.IsCoveredByResidues x n ↔ Green46.IsCoveredByResidues 139 n := by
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
  exact IsGreatest.csSup_eq ⟨(equivalent 413).mpr cover_lower, fun n hn =>
    (cover_iff even n).mp ((equivalent n).mp hn)⟩

#print axioms coversFromPrimes_flip
#print axioms no_cover_of_even_profile
#print axioms integer_cover
#print axioms cover_lower
#print axioms not_cover_upper
#print axioms cover_iff
#print axioms exact_of_even

end Fleet687.Bounds139
