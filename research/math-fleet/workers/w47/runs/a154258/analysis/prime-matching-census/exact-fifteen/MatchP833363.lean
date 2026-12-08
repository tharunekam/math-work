module
prelude
public import MatchFactor

@[expose] public section
namespace A154258.PrimeMatching
theorem p833363b2 : Excludes 833363 2 34 := checked_range 833363 2 32 (by decide +kernel)
theorem p833363b34 : Excludes 833363 34 66 := checked_range 833363 34 32 (by decide +kernel)
theorem p833363b66 : Excludes 833363 66 98 := checked_range 833363 66 32 (by decide +kernel)
theorem p833363b98 : Excludes 833363 98 130 := checked_range 833363 98 32 (by decide +kernel)
theorem p833363b130 : Excludes 833363 130 162 := checked_range 833363 130 32 (by decide +kernel)
theorem p833363b162 : Excludes 833363 162 194 := checked_range 833363 162 32 (by decide +kernel)
theorem p833363b194 : Excludes 833363 194 226 := checked_range 833363 194 32 (by decide +kernel)
theorem p833363b226 : Excludes 833363 226 258 := checked_range 833363 226 32 (by decide +kernel)
theorem p833363b258 : Excludes 833363 258 290 := checked_range 833363 258 32 (by decide +kernel)
theorem p833363b290 : Excludes 833363 290 322 := checked_range 833363 290 32 (by decide +kernel)
theorem p833363b322 : Excludes 833363 322 354 := checked_range 833363 322 32 (by decide +kernel)
theorem p833363b354 : Excludes 833363 354 386 := checked_range 833363 354 32 (by decide +kernel)
theorem p833363b386 : Excludes 833363 386 418 := checked_range 833363 386 32 (by decide +kernel)
theorem p833363b418 : Excludes 833363 418 450 := checked_range 833363 418 32 (by decide +kernel)
theorem p833363b450 : Excludes 833363 450 482 := checked_range 833363 450 32 (by decide +kernel)
theorem p833363b482 : Excludes 833363 482 514 := checked_range 833363 482 32 (by decide +kernel)
theorem p833363b514 : Excludes 833363 514 546 := checked_range 833363 514 32 (by decide +kernel)
theorem p833363b546 : Excludes 833363 546 578 := checked_range 833363 546 32 (by decide +kernel)
theorem p833363b578 : Excludes 833363 578 610 := checked_range 833363 578 32 (by decide +kernel)
theorem p833363b610 : Excludes 833363 610 642 := checked_range 833363 610 32 (by decide +kernel)
theorem p833363b642 : Excludes 833363 642 674 := checked_range 833363 642 32 (by decide +kernel)
theorem p833363b674 : Excludes 833363 674 706 := checked_range 833363 674 32 (by decide +kernel)
theorem p833363b706 : Excludes 833363 706 738 := checked_range 833363 706 32 (by decide +kernel)
theorem p833363b738 : Excludes 833363 738 770 := checked_range 833363 738 32 (by decide +kernel)
theorem p833363b770 : Excludes 833363 770 802 := checked_range 833363 770 32 (by decide +kernel)
theorem p833363b802 : Excludes 833363 802 834 := checked_range 833363 802 32 (by decide +kernel)
theorem p833363b834 : Excludes 833363 834 866 := checked_range 833363 834 32 (by decide +kernel)
theorem p833363b866 : Excludes 833363 866 898 := checked_range 833363 866 32 (by decide +kernel)
theorem p833363b898 : Excludes 833363 898 913 := checked_range 833363 898 15 (by decide +kernel)
theorem p833363 : PrimeFactorProperty 833363 := prime_of_trial (k:=912) (by decide) (by decide) (exclude_join (exclude_join (exclude_join (exclude_join p833363b2 (exclude_join p833363b34 p833363b66)) (exclude_join (exclude_join p833363b98 p833363b130) (exclude_join p833363b162 p833363b194))) (exclude_join (exclude_join p833363b226 (exclude_join p833363b258 p833363b290)) (exclude_join (exclude_join p833363b322 p833363b354) (exclude_join p833363b386 p833363b418)))) (exclude_join (exclude_join (exclude_join p833363b450 (exclude_join p833363b482 p833363b514)) (exclude_join (exclude_join p833363b546 p833363b578) (exclude_join p833363b610 p833363b642))) (exclude_join (exclude_join (exclude_join p833363b674 p833363b706) (exclude_join p833363b738 p833363b770)) (exclude_join (exclude_join p833363b802 p833363b834) (exclude_join p833363b866 p833363b898)))))
end A154258.PrimeMatching
