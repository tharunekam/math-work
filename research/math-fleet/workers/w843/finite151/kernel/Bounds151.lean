import FormalConjectures.ErdosProblems.«687»
import Spec151

/-! Canonical endpoint conversion for the width-450 even-normalized cover problem. -/

namespace Fleet687.Bounds151

abbrev spec := Fleet687.Exact151.spec
abbrev primes := spec.primes
abbrev CoversFromPrimes := Fleet687.Weighted.CoversFromPrimes spec
abbrev BlockedFromPrimes := Fleet687.Weighted.BlockedFromPrimes spec

set_option maxRecDepth 100000
set_option maxHeartbeats 20000000

def flipAssignment (a : Nat → Nat) (p : Nat) : Nat := 451 - (a p % p)

private theorem flipTable : ∀ p ∈ primes, ∀ n ∈ List.range 451,
    (451 - n) % p = (451 - (n % p)) % p := by decide +kernel

theorem coversFromPrimes_flip (a : Nat → Nat) (cover : CoversFromPrimes a) :
    CoversFromPrimes (flipAssignment a) := by
  intro m lower upper
  change m ≤ 450 at upper
  let n := 451 - m
  have n1 : 1 ≤ n := by dsimp [n]; omega
  have n132 : n ≤ 450 := by dsimp [n]; omega
  obtain ⟨p, hp, hit⟩ := cover n n1 n132
  refine ⟨p, hp, ?_⟩
  have hn : 451 - n = m := by dsimp [n]; omega
  have transfer := flipTable p hp n (List.mem_range.mpr (by omega))
  rw [hn, hit] at transfer
  exact transfer

/-- Reflection of the 450 sites exchanges the two possible parity classes. -/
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
    change (451 - a 2 % 2) % 2 = 0
    rw [one]


def residue : Nat → Nat
  | 2 => 1
  | 3 => 2
  | 5 => 2
  | 7 => 4
  | 11 => 4
  | 13 => 3
  | 17 => 6
  | 19 => 14
  | 23 => 8
  | 29 => 10
  | 31 => 23
  | 37 => 27
  | 41 => 37
  | 43 => 5
  | 47 => 12
  | 53 => 37
  | 59 => 36
  | 61 => 43
  | 67 => 57
  | 71 => 66
  | 73 => 28
  | 79 => 76
  | 83 => 67
  | 89 => 7
  | 97 => 93
  | 101 => 14
  | 103 => 24
  | 107 => 49
  | 109 => 39
  | 113 => 84
  | 127 => 34
  | 131 => 37
  | 137 => 30
  | 139 => 58
  | 149 => 115
  | 151 => 118
  | _ => 0


theorem integer_cover : ∀ m : Nat, 1 ≤ m → m ≤ 449 →
    ∃ p ∈ primes, m % p = residue p % p := by
  have checked : ∀ m ∈ List.range 450, 1 ≤ m →
      ∃ p ∈ primes, m % p = residue p % p := by decide +kernel
  intro m positive bounded
  exact checked m (List.mem_range.mpr (by omega)) positive

theorem cover_lower : Green46.IsCoveredByResidues 151 449 := by
  have prime_list : ∀ p ∈ primes, p ≤ 151 ∧ p.Prime := by decide +kernel
  refine ⟨residue, ?_⟩
  intro m hm
  obtain ⟨lo, hi⟩ := Finset.mem_Icc.mp hm
  obtain ⟨p, hp, hit⟩ := integer_cover m lo hi
  exact ⟨p, (prime_list p hp).1, (prime_list p hp).2, hit⟩

theorem not_cover_upper (even : BlockedFromPrimes [(2,0)]) : ¬ Green46.IsCoveredByResidues 151 450 := by
  have complete : ∀ p : Fin 152, p.val.Prime → p.val ∈ primes := by decide +kernel
  rintro ⟨a, whole⟩
  apply no_cover_of_even_profile even
  refine ⟨a, ?_⟩
  intro m lo hi
  obtain ⟨p, limit, hp, hit⟩ := whole m (Finset.mem_Icc.mpr ⟨lo, hi⟩)
  exact ⟨p, complete ⟨p, by omega⟩ hp, hit⟩

theorem cover_iff (even : BlockedFromPrimes [(2,0)]) (n : ℕ) : Green46.IsCoveredByResidues 151 n ↔ n ≤ 449 := by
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

theorem exact_of_even (even : BlockedFromPrimes [(2,0)]) {x : ℕ} (lo : 151 ≤ x) (hi : x ≤ 156) :
    Erdos687.Y x = 449 := by
  have gap : ∀ p : Fin 157, p.val.Prime → p.val ≤ 151 := by decide +kernel
  have equivalent (n : ℕ) :
      Green46.IsCoveredByResidues x n ↔ Green46.IsCoveredByResidues 151 n := by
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
  exact IsGreatest.csSup_eq ⟨(equivalent 449).mpr cover_lower, fun n hn =>
    (cover_iff even n).mp ((equivalent n).mp hn)⟩

#print axioms coversFromPrimes_flip
#print axioms no_cover_of_even_profile
#print axioms integer_cover
#print axioms cover_lower
#print axioms not_cover_upper
#print axioms cover_iff
#print axioms exact_of_even

end Fleet687.Bounds151
