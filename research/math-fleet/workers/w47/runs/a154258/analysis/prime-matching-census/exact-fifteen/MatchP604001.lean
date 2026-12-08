module
prelude
public import MatchFactor

@[expose] public section
namespace A154258.PrimeMatching
theorem p604001b2 : Excludes 604001 2 34 := checked_range 604001 2 32 (by decide +kernel)
theorem p604001b34 : Excludes 604001 34 66 := checked_range 604001 34 32 (by decide +kernel)
theorem p604001b66 : Excludes 604001 66 98 := checked_range 604001 66 32 (by decide +kernel)
theorem p604001b98 : Excludes 604001 98 130 := checked_range 604001 98 32 (by decide +kernel)
theorem p604001b130 : Excludes 604001 130 162 := checked_range 604001 130 32 (by decide +kernel)
theorem p604001b162 : Excludes 604001 162 194 := checked_range 604001 162 32 (by decide +kernel)
theorem p604001b194 : Excludes 604001 194 226 := checked_range 604001 194 32 (by decide +kernel)
theorem p604001b226 : Excludes 604001 226 258 := checked_range 604001 226 32 (by decide +kernel)
theorem p604001b258 : Excludes 604001 258 290 := checked_range 604001 258 32 (by decide +kernel)
theorem p604001b290 : Excludes 604001 290 322 := checked_range 604001 290 32 (by decide +kernel)
theorem p604001b322 : Excludes 604001 322 354 := checked_range 604001 322 32 (by decide +kernel)
theorem p604001b354 : Excludes 604001 354 386 := checked_range 604001 354 32 (by decide +kernel)
theorem p604001b386 : Excludes 604001 386 418 := checked_range 604001 386 32 (by decide +kernel)
theorem p604001b418 : Excludes 604001 418 450 := checked_range 604001 418 32 (by decide +kernel)
theorem p604001b450 : Excludes 604001 450 482 := checked_range 604001 450 32 (by decide +kernel)
theorem p604001b482 : Excludes 604001 482 514 := checked_range 604001 482 32 (by decide +kernel)
theorem p604001b514 : Excludes 604001 514 546 := checked_range 604001 514 32 (by decide +kernel)
theorem p604001b546 : Excludes 604001 546 578 := checked_range 604001 546 32 (by decide +kernel)
theorem p604001b578 : Excludes 604001 578 610 := checked_range 604001 578 32 (by decide +kernel)
theorem p604001b610 : Excludes 604001 610 642 := checked_range 604001 610 32 (by decide +kernel)
theorem p604001b642 : Excludes 604001 642 674 := checked_range 604001 642 32 (by decide +kernel)
theorem p604001b674 : Excludes 604001 674 706 := checked_range 604001 674 32 (by decide +kernel)
theorem p604001b706 : Excludes 604001 706 738 := checked_range 604001 706 32 (by decide +kernel)
theorem p604001b738 : Excludes 604001 738 770 := checked_range 604001 738 32 (by decide +kernel)
theorem p604001b770 : Excludes 604001 770 778 := checked_range 604001 770 8 (by decide +kernel)
theorem p604001 : PrimeFactorProperty 604001 := prime_of_trial (k:=777) (by decide) (by decide) (exclude_join (exclude_join (exclude_join (exclude_join p604001b2 (exclude_join p604001b34 p604001b66)) (exclude_join p604001b98 (exclude_join p604001b130 p604001b162))) (exclude_join (exclude_join p604001b194 (exclude_join p604001b226 p604001b258)) (exclude_join p604001b290 (exclude_join p604001b322 p604001b354)))) (exclude_join (exclude_join (exclude_join p604001b386 (exclude_join p604001b418 p604001b450)) (exclude_join p604001b482 (exclude_join p604001b514 p604001b546))) (exclude_join (exclude_join p604001b578 (exclude_join p604001b610 p604001b642)) (exclude_join (exclude_join p604001b674 p604001b706) (exclude_join p604001b738 p604001b770)))))
end A154258.PrimeMatching
