module
prelude
public import MatchFactor

@[expose] public section
namespace A154258.PrimeMatching
theorem p962131b2 : Excludes 962131 2 34 := checked_range 962131 2 32 (by decide +kernel)
theorem p962131b34 : Excludes 962131 34 66 := checked_range 962131 34 32 (by decide +kernel)
theorem p962131b66 : Excludes 962131 66 98 := checked_range 962131 66 32 (by decide +kernel)
theorem p962131b98 : Excludes 962131 98 130 := checked_range 962131 98 32 (by decide +kernel)
theorem p962131b130 : Excludes 962131 130 162 := checked_range 962131 130 32 (by decide +kernel)
theorem p962131b162 : Excludes 962131 162 194 := checked_range 962131 162 32 (by decide +kernel)
theorem p962131b194 : Excludes 962131 194 226 := checked_range 962131 194 32 (by decide +kernel)
theorem p962131b226 : Excludes 962131 226 258 := checked_range 962131 226 32 (by decide +kernel)
theorem p962131b258 : Excludes 962131 258 290 := checked_range 962131 258 32 (by decide +kernel)
theorem p962131b290 : Excludes 962131 290 322 := checked_range 962131 290 32 (by decide +kernel)
theorem p962131b322 : Excludes 962131 322 354 := checked_range 962131 322 32 (by decide +kernel)
theorem p962131b354 : Excludes 962131 354 386 := checked_range 962131 354 32 (by decide +kernel)
theorem p962131b386 : Excludes 962131 386 418 := checked_range 962131 386 32 (by decide +kernel)
theorem p962131b418 : Excludes 962131 418 450 := checked_range 962131 418 32 (by decide +kernel)
theorem p962131b450 : Excludes 962131 450 482 := checked_range 962131 450 32 (by decide +kernel)
theorem p962131b482 : Excludes 962131 482 514 := checked_range 962131 482 32 (by decide +kernel)
theorem p962131b514 : Excludes 962131 514 546 := checked_range 962131 514 32 (by decide +kernel)
theorem p962131b546 : Excludes 962131 546 578 := checked_range 962131 546 32 (by decide +kernel)
theorem p962131b578 : Excludes 962131 578 610 := checked_range 962131 578 32 (by decide +kernel)
theorem p962131b610 : Excludes 962131 610 642 := checked_range 962131 610 32 (by decide +kernel)
theorem p962131b642 : Excludes 962131 642 674 := checked_range 962131 642 32 (by decide +kernel)
theorem p962131b674 : Excludes 962131 674 706 := checked_range 962131 674 32 (by decide +kernel)
theorem p962131b706 : Excludes 962131 706 738 := checked_range 962131 706 32 (by decide +kernel)
theorem p962131b738 : Excludes 962131 738 770 := checked_range 962131 738 32 (by decide +kernel)
theorem p962131b770 : Excludes 962131 770 802 := checked_range 962131 770 32 (by decide +kernel)
theorem p962131b802 : Excludes 962131 802 834 := checked_range 962131 802 32 (by decide +kernel)
theorem p962131b834 : Excludes 962131 834 866 := checked_range 962131 834 32 (by decide +kernel)
theorem p962131b866 : Excludes 962131 866 898 := checked_range 962131 866 32 (by decide +kernel)
theorem p962131b898 : Excludes 962131 898 930 := checked_range 962131 898 32 (by decide +kernel)
theorem p962131b930 : Excludes 962131 930 962 := checked_range 962131 930 32 (by decide +kernel)
theorem p962131b962 : Excludes 962131 962 981 := checked_range 962131 962 19 (by decide +kernel)
theorem p962131 : PrimeFactorProperty 962131 := prime_of_trial (k:=980) (by decide) (by decide) (exclude_join (exclude_join (exclude_join (exclude_join p962131b2 (exclude_join p962131b34 p962131b66)) (exclude_join (exclude_join p962131b98 p962131b130) (exclude_join p962131b162 p962131b194))) (exclude_join (exclude_join (exclude_join p962131b226 p962131b258) (exclude_join p962131b290 p962131b322)) (exclude_join (exclude_join p962131b354 p962131b386) (exclude_join p962131b418 p962131b450)))) (exclude_join (exclude_join (exclude_join (exclude_join p962131b482 p962131b514) (exclude_join p962131b546 p962131b578)) (exclude_join (exclude_join p962131b610 p962131b642) (exclude_join p962131b674 p962131b706))) (exclude_join (exclude_join (exclude_join p962131b738 p962131b770) (exclude_join p962131b802 p962131b834)) (exclude_join (exclude_join p962131b866 p962131b898) (exclude_join p962131b930 p962131b962)))))
end A154258.PrimeMatching
