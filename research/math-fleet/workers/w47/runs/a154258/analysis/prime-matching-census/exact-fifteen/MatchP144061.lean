module
prelude
public import MatchFactor

@[expose] public section
namespace A154258.PrimeMatching
theorem p144061b2 : Excludes 144061 2 34 := checked_range 144061 2 32 (by decide +kernel)
theorem p144061b34 : Excludes 144061 34 66 := checked_range 144061 34 32 (by decide +kernel)
theorem p144061b66 : Excludes 144061 66 98 := checked_range 144061 66 32 (by decide +kernel)
theorem p144061b98 : Excludes 144061 98 130 := checked_range 144061 98 32 (by decide +kernel)
theorem p144061b130 : Excludes 144061 130 162 := checked_range 144061 130 32 (by decide +kernel)
theorem p144061b162 : Excludes 144061 162 194 := checked_range 144061 162 32 (by decide +kernel)
theorem p144061b194 : Excludes 144061 194 226 := checked_range 144061 194 32 (by decide +kernel)
theorem p144061b226 : Excludes 144061 226 258 := checked_range 144061 226 32 (by decide +kernel)
theorem p144061b258 : Excludes 144061 258 290 := checked_range 144061 258 32 (by decide +kernel)
theorem p144061b290 : Excludes 144061 290 322 := checked_range 144061 290 32 (by decide +kernel)
theorem p144061b322 : Excludes 144061 322 354 := checked_range 144061 322 32 (by decide +kernel)
theorem p144061b354 : Excludes 144061 354 380 := checked_range 144061 354 26 (by decide +kernel)
theorem p144061 : PrimeFactorProperty 144061 := prime_of_trial (k:=379) (by decide) (by decide) (exclude_join (exclude_join (exclude_join p144061b2 (exclude_join p144061b34 p144061b66)) (exclude_join p144061b98 (exclude_join p144061b130 p144061b162))) (exclude_join (exclude_join p144061b194 (exclude_join p144061b226 p144061b258)) (exclude_join p144061b290 (exclude_join p144061b322 p144061b354))))
end A154258.PrimeMatching
