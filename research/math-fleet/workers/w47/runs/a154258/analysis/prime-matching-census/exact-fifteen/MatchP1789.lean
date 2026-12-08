module
prelude
public import MatchFactor

@[expose] public section
namespace A154258.PrimeMatching
theorem p1789b2 : Excludes 1789 2 34 := checked_range 1789 2 32 (by decide +kernel)
theorem p1789b34 : Excludes 1789 34 43 := checked_range 1789 34 9 (by decide +kernel)
theorem p1789 : PrimeFactorProperty 1789 := prime_of_trial (k:=42) (by decide) (by decide) (exclude_join p1789b2 p1789b34)
end A154258.PrimeMatching
