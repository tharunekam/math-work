module
prelude
public import MatchFactor

@[expose] public section
namespace A154258.PrimeMatching
theorem p779659b2 : Excludes 779659 2 34 := checked_range 779659 2 32 (by decide +kernel)
theorem p779659b34 : Excludes 779659 34 66 := checked_range 779659 34 32 (by decide +kernel)
theorem p779659b66 : Excludes 779659 66 98 := checked_range 779659 66 32 (by decide +kernel)
theorem p779659b98 : Excludes 779659 98 130 := checked_range 779659 98 32 (by decide +kernel)
theorem p779659b130 : Excludes 779659 130 162 := checked_range 779659 130 32 (by decide +kernel)
theorem p779659b162 : Excludes 779659 162 194 := checked_range 779659 162 32 (by decide +kernel)
theorem p779659b194 : Excludes 779659 194 226 := checked_range 779659 194 32 (by decide +kernel)
theorem p779659b226 : Excludes 779659 226 258 := checked_range 779659 226 32 (by decide +kernel)
theorem p779659b258 : Excludes 779659 258 290 := checked_range 779659 258 32 (by decide +kernel)
theorem p779659b290 : Excludes 779659 290 322 := checked_range 779659 290 32 (by decide +kernel)
theorem p779659b322 : Excludes 779659 322 354 := checked_range 779659 322 32 (by decide +kernel)
theorem p779659b354 : Excludes 779659 354 386 := checked_range 779659 354 32 (by decide +kernel)
theorem p779659b386 : Excludes 779659 386 418 := checked_range 779659 386 32 (by decide +kernel)
theorem p779659b418 : Excludes 779659 418 450 := checked_range 779659 418 32 (by decide +kernel)
theorem p779659b450 : Excludes 779659 450 482 := checked_range 779659 450 32 (by decide +kernel)
theorem p779659b482 : Excludes 779659 482 514 := checked_range 779659 482 32 (by decide +kernel)
theorem p779659b514 : Excludes 779659 514 546 := checked_range 779659 514 32 (by decide +kernel)
theorem p779659b546 : Excludes 779659 546 578 := checked_range 779659 546 32 (by decide +kernel)
theorem p779659b578 : Excludes 779659 578 610 := checked_range 779659 578 32 (by decide +kernel)
theorem p779659b610 : Excludes 779659 610 642 := checked_range 779659 610 32 (by decide +kernel)
theorem p779659b642 : Excludes 779659 642 674 := checked_range 779659 642 32 (by decide +kernel)
theorem p779659b674 : Excludes 779659 674 706 := checked_range 779659 674 32 (by decide +kernel)
theorem p779659b706 : Excludes 779659 706 738 := checked_range 779659 706 32 (by decide +kernel)
theorem p779659b738 : Excludes 779659 738 770 := checked_range 779659 738 32 (by decide +kernel)
theorem p779659b770 : Excludes 779659 770 802 := checked_range 779659 770 32 (by decide +kernel)
theorem p779659b802 : Excludes 779659 802 834 := checked_range 779659 802 32 (by decide +kernel)
theorem p779659b834 : Excludes 779659 834 866 := checked_range 779659 834 32 (by decide +kernel)
theorem p779659b866 : Excludes 779659 866 883 := checked_range 779659 866 17 (by decide +kernel)
theorem p779659 : PrimeFactorProperty 779659 := prime_of_trial (k:=882) (by decide) (by decide) (exclude_join (exclude_join (exclude_join (exclude_join p779659b2 (exclude_join p779659b34 p779659b66)) (exclude_join (exclude_join p779659b98 p779659b130) (exclude_join p779659b162 p779659b194))) (exclude_join (exclude_join p779659b226 (exclude_join p779659b258 p779659b290)) (exclude_join (exclude_join p779659b322 p779659b354) (exclude_join p779659b386 p779659b418)))) (exclude_join (exclude_join (exclude_join p779659b450 (exclude_join p779659b482 p779659b514)) (exclude_join (exclude_join p779659b546 p779659b578) (exclude_join p779659b610 p779659b642))) (exclude_join (exclude_join p779659b674 (exclude_join p779659b706 p779659b738)) (exclude_join (exclude_join p779659b770 p779659b802) (exclude_join p779659b834 p779659b866)))))
end A154258.PrimeMatching
