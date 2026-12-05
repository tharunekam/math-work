prelude
import WeightedLeaf61Core
import Init.Data.List.Nat.Range
import Init.Data.Nat.Div.Lemmas
import Init.Omega

namespace Fleet687.Exact61
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000

def flipAssignment (a : Nat → Nat) (p : Nat) : Nat := 133 - (a p % p)

private theorem flipTable : ∀ p ∈ primes, ∀ n ∈ List.range 133,
    (133 - n) % p = (133 - (n % p)) % p := by decide +kernel

theorem coversFromPrimes_flip (a : Nat → Nat) (cover : CoversFromPrimes a) :
    CoversFromPrimes (flipAssignment a) := by
  intro m lower upper
  let n := 133 - m
  have n1 : 1 ≤ n := by dsimp [n]; omega
  have n132 : n ≤ 132 := by dsimp [n]; omega
  obtain ⟨p, hp, hit⟩ := cover n n1 n132
  refine ⟨p, hp, ?_⟩
  have hn : 133 - n = m := by dsimp [n]; omega
  have transfer := flipTable p hp n (List.mem_range.mpr (by omega))
  rw [hn, hit] at transfer
  exact transfer

/-- Reflection of the 132 sites exchanges the two possible parity classes. -/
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
    change (133 - a 2 % 2) % 2 = 0
    rw [one]

end Fleet687.Exact61

#print axioms Fleet687.Exact61.coversFromPrimes_flip
#print axioms Fleet687.Exact61.no_cover_of_even_profile
