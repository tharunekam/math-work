module
prelude
public import MatchFactor

@[expose] public section
namespace A154258.PrimeMatching
theorem p955363b2 : Excludes 955363 2 34 := checked_range 955363 2 32 (by decide +kernel)
theorem p955363b34 : Excludes 955363 34 66 := checked_range 955363 34 32 (by decide +kernel)
theorem p955363b66 : Excludes 955363 66 98 := checked_range 955363 66 32 (by decide +kernel)
theorem p955363b98 : Excludes 955363 98 130 := checked_range 955363 98 32 (by decide +kernel)
theorem p955363b130 : Excludes 955363 130 162 := checked_range 955363 130 32 (by decide +kernel)
theorem p955363b162 : Excludes 955363 162 194 := checked_range 955363 162 32 (by decide +kernel)
theorem p955363b194 : Excludes 955363 194 226 := checked_range 955363 194 32 (by decide +kernel)
theorem p955363b226 : Excludes 955363 226 258 := checked_range 955363 226 32 (by decide +kernel)
theorem p955363b258 : Excludes 955363 258 290 := checked_range 955363 258 32 (by decide +kernel)
theorem p955363b290 : Excludes 955363 290 322 := checked_range 955363 290 32 (by decide +kernel)
theorem p955363b322 : Excludes 955363 322 354 := checked_range 955363 322 32 (by decide +kernel)
theorem p955363b354 : Excludes 955363 354 386 := checked_range 955363 354 32 (by decide +kernel)
theorem p955363b386 : Excludes 955363 386 418 := checked_range 955363 386 32 (by decide +kernel)
theorem p955363b418 : Excludes 955363 418 450 := checked_range 955363 418 32 (by decide +kernel)
theorem p955363b450 : Excludes 955363 450 482 := checked_range 955363 450 32 (by decide +kernel)
theorem p955363b482 : Excludes 955363 482 514 := checked_range 955363 482 32 (by decide +kernel)
theorem p955363b514 : Excludes 955363 514 546 := checked_range 955363 514 32 (by decide +kernel)
theorem p955363b546 : Excludes 955363 546 578 := checked_range 955363 546 32 (by decide +kernel)
theorem p955363b578 : Excludes 955363 578 610 := checked_range 955363 578 32 (by decide +kernel)
theorem p955363b610 : Excludes 955363 610 642 := checked_range 955363 610 32 (by decide +kernel)
theorem p955363b642 : Excludes 955363 642 674 := checked_range 955363 642 32 (by decide +kernel)
theorem p955363b674 : Excludes 955363 674 706 := checked_range 955363 674 32 (by decide +kernel)
theorem p955363b706 : Excludes 955363 706 738 := checked_range 955363 706 32 (by decide +kernel)
theorem p955363b738 : Excludes 955363 738 770 := checked_range 955363 738 32 (by decide +kernel)
theorem p955363b770 : Excludes 955363 770 802 := checked_range 955363 770 32 (by decide +kernel)
theorem p955363b802 : Excludes 955363 802 834 := checked_range 955363 802 32 (by decide +kernel)
theorem p955363b834 : Excludes 955363 834 866 := checked_range 955363 834 32 (by decide +kernel)
theorem p955363b866 : Excludes 955363 866 898 := checked_range 955363 866 32 (by decide +kernel)
theorem p955363b898 : Excludes 955363 898 930 := checked_range 955363 898 32 (by decide +kernel)
theorem p955363b930 : Excludes 955363 930 962 := checked_range 955363 930 32 (by decide +kernel)
theorem p955363b962 : Excludes 955363 962 978 := checked_range 955363 962 16 (by decide +kernel)
theorem p955363 : PrimeFactorProperty 955363 := prime_of_trial (k:=977) (by decide) (by decide) (exclude_join (exclude_join (exclude_join (exclude_join p955363b2 (exclude_join p955363b34 p955363b66)) (exclude_join (exclude_join p955363b98 p955363b130) (exclude_join p955363b162 p955363b194))) (exclude_join (exclude_join (exclude_join p955363b226 p955363b258) (exclude_join p955363b290 p955363b322)) (exclude_join (exclude_join p955363b354 p955363b386) (exclude_join p955363b418 p955363b450)))) (exclude_join (exclude_join (exclude_join (exclude_join p955363b482 p955363b514) (exclude_join p955363b546 p955363b578)) (exclude_join (exclude_join p955363b610 p955363b642) (exclude_join p955363b674 p955363b706))) (exclude_join (exclude_join (exclude_join p955363b738 p955363b770) (exclude_join p955363b802 p955363b834)) (exclude_join (exclude_join p955363b866 p955363b898) (exclude_join p955363b930 p955363b962)))))
end A154258.PrimeMatching
