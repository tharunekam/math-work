module
prelude
public import MatchFactor

@[expose] public section
namespace A154258.PrimeMatching
theorem p929293b2 : Excludes 929293 2 34 := checked_range 929293 2 32 (by decide +kernel)
theorem p929293b34 : Excludes 929293 34 66 := checked_range 929293 34 32 (by decide +kernel)
theorem p929293b66 : Excludes 929293 66 98 := checked_range 929293 66 32 (by decide +kernel)
theorem p929293b98 : Excludes 929293 98 130 := checked_range 929293 98 32 (by decide +kernel)
theorem p929293b130 : Excludes 929293 130 162 := checked_range 929293 130 32 (by decide +kernel)
theorem p929293b162 : Excludes 929293 162 194 := checked_range 929293 162 32 (by decide +kernel)
theorem p929293b194 : Excludes 929293 194 226 := checked_range 929293 194 32 (by decide +kernel)
theorem p929293b226 : Excludes 929293 226 258 := checked_range 929293 226 32 (by decide +kernel)
theorem p929293b258 : Excludes 929293 258 290 := checked_range 929293 258 32 (by decide +kernel)
theorem p929293b290 : Excludes 929293 290 322 := checked_range 929293 290 32 (by decide +kernel)
theorem p929293b322 : Excludes 929293 322 354 := checked_range 929293 322 32 (by decide +kernel)
theorem p929293b354 : Excludes 929293 354 386 := checked_range 929293 354 32 (by decide +kernel)
theorem p929293b386 : Excludes 929293 386 418 := checked_range 929293 386 32 (by decide +kernel)
theorem p929293b418 : Excludes 929293 418 450 := checked_range 929293 418 32 (by decide +kernel)
theorem p929293b450 : Excludes 929293 450 482 := checked_range 929293 450 32 (by decide +kernel)
theorem p929293b482 : Excludes 929293 482 514 := checked_range 929293 482 32 (by decide +kernel)
theorem p929293b514 : Excludes 929293 514 546 := checked_range 929293 514 32 (by decide +kernel)
theorem p929293b546 : Excludes 929293 546 578 := checked_range 929293 546 32 (by decide +kernel)
theorem p929293b578 : Excludes 929293 578 610 := checked_range 929293 578 32 (by decide +kernel)
theorem p929293b610 : Excludes 929293 610 642 := checked_range 929293 610 32 (by decide +kernel)
theorem p929293b642 : Excludes 929293 642 674 := checked_range 929293 642 32 (by decide +kernel)
theorem p929293b674 : Excludes 929293 674 706 := checked_range 929293 674 32 (by decide +kernel)
theorem p929293b706 : Excludes 929293 706 738 := checked_range 929293 706 32 (by decide +kernel)
theorem p929293b738 : Excludes 929293 738 770 := checked_range 929293 738 32 (by decide +kernel)
theorem p929293b770 : Excludes 929293 770 802 := checked_range 929293 770 32 (by decide +kernel)
theorem p929293b802 : Excludes 929293 802 834 := checked_range 929293 802 32 (by decide +kernel)
theorem p929293b834 : Excludes 929293 834 866 := checked_range 929293 834 32 (by decide +kernel)
theorem p929293b866 : Excludes 929293 866 898 := checked_range 929293 866 32 (by decide +kernel)
theorem p929293b898 : Excludes 929293 898 930 := checked_range 929293 898 32 (by decide +kernel)
theorem p929293b930 : Excludes 929293 930 962 := checked_range 929293 930 32 (by decide +kernel)
theorem p929293b962 : Excludes 929293 962 964 := checked_range 929293 962 2 (by decide +kernel)
theorem p929293 : PrimeFactorProperty 929293 := prime_of_trial (k:=963) (by decide) (by decide) (exclude_join (exclude_join (exclude_join (exclude_join p929293b2 (exclude_join p929293b34 p929293b66)) (exclude_join (exclude_join p929293b98 p929293b130) (exclude_join p929293b162 p929293b194))) (exclude_join (exclude_join (exclude_join p929293b226 p929293b258) (exclude_join p929293b290 p929293b322)) (exclude_join (exclude_join p929293b354 p929293b386) (exclude_join p929293b418 p929293b450)))) (exclude_join (exclude_join (exclude_join (exclude_join p929293b482 p929293b514) (exclude_join p929293b546 p929293b578)) (exclude_join (exclude_join p929293b610 p929293b642) (exclude_join p929293b674 p929293b706))) (exclude_join (exclude_join (exclude_join p929293b738 p929293b770) (exclude_join p929293b802 p929293b834)) (exclude_join (exclude_join p929293b866 p929293b898) (exclude_join p929293b930 p929293b962)))))
end A154258.PrimeMatching
