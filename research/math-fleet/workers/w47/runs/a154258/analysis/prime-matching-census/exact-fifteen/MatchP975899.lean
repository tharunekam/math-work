module
prelude
public import MatchFactor

@[expose] public section
namespace A154258.PrimeMatching
theorem p975899b2 : Excludes 975899 2 34 := checked_range 975899 2 32 (by decide +kernel)
theorem p975899b34 : Excludes 975899 34 66 := checked_range 975899 34 32 (by decide +kernel)
theorem p975899b66 : Excludes 975899 66 98 := checked_range 975899 66 32 (by decide +kernel)
theorem p975899b98 : Excludes 975899 98 130 := checked_range 975899 98 32 (by decide +kernel)
theorem p975899b130 : Excludes 975899 130 162 := checked_range 975899 130 32 (by decide +kernel)
theorem p975899b162 : Excludes 975899 162 194 := checked_range 975899 162 32 (by decide +kernel)
theorem p975899b194 : Excludes 975899 194 226 := checked_range 975899 194 32 (by decide +kernel)
theorem p975899b226 : Excludes 975899 226 258 := checked_range 975899 226 32 (by decide +kernel)
theorem p975899b258 : Excludes 975899 258 290 := checked_range 975899 258 32 (by decide +kernel)
theorem p975899b290 : Excludes 975899 290 322 := checked_range 975899 290 32 (by decide +kernel)
theorem p975899b322 : Excludes 975899 322 354 := checked_range 975899 322 32 (by decide +kernel)
theorem p975899b354 : Excludes 975899 354 386 := checked_range 975899 354 32 (by decide +kernel)
theorem p975899b386 : Excludes 975899 386 418 := checked_range 975899 386 32 (by decide +kernel)
theorem p975899b418 : Excludes 975899 418 450 := checked_range 975899 418 32 (by decide +kernel)
theorem p975899b450 : Excludes 975899 450 482 := checked_range 975899 450 32 (by decide +kernel)
theorem p975899b482 : Excludes 975899 482 514 := checked_range 975899 482 32 (by decide +kernel)
theorem p975899b514 : Excludes 975899 514 546 := checked_range 975899 514 32 (by decide +kernel)
theorem p975899b546 : Excludes 975899 546 578 := checked_range 975899 546 32 (by decide +kernel)
theorem p975899b578 : Excludes 975899 578 610 := checked_range 975899 578 32 (by decide +kernel)
theorem p975899b610 : Excludes 975899 610 642 := checked_range 975899 610 32 (by decide +kernel)
theorem p975899b642 : Excludes 975899 642 674 := checked_range 975899 642 32 (by decide +kernel)
theorem p975899b674 : Excludes 975899 674 706 := checked_range 975899 674 32 (by decide +kernel)
theorem p975899b706 : Excludes 975899 706 738 := checked_range 975899 706 32 (by decide +kernel)
theorem p975899b738 : Excludes 975899 738 770 := checked_range 975899 738 32 (by decide +kernel)
theorem p975899b770 : Excludes 975899 770 802 := checked_range 975899 770 32 (by decide +kernel)
theorem p975899b802 : Excludes 975899 802 834 := checked_range 975899 802 32 (by decide +kernel)
theorem p975899b834 : Excludes 975899 834 866 := checked_range 975899 834 32 (by decide +kernel)
theorem p975899b866 : Excludes 975899 866 898 := checked_range 975899 866 32 (by decide +kernel)
theorem p975899b898 : Excludes 975899 898 930 := checked_range 975899 898 32 (by decide +kernel)
theorem p975899b930 : Excludes 975899 930 962 := checked_range 975899 930 32 (by decide +kernel)
theorem p975899b962 : Excludes 975899 962 988 := checked_range 975899 962 26 (by decide +kernel)
theorem p975899 : PrimeFactorProperty 975899 := prime_of_trial (k:=987) (by decide) (by decide) (exclude_join (exclude_join (exclude_join (exclude_join p975899b2 (exclude_join p975899b34 p975899b66)) (exclude_join (exclude_join p975899b98 p975899b130) (exclude_join p975899b162 p975899b194))) (exclude_join (exclude_join (exclude_join p975899b226 p975899b258) (exclude_join p975899b290 p975899b322)) (exclude_join (exclude_join p975899b354 p975899b386) (exclude_join p975899b418 p975899b450)))) (exclude_join (exclude_join (exclude_join (exclude_join p975899b482 p975899b514) (exclude_join p975899b546 p975899b578)) (exclude_join (exclude_join p975899b610 p975899b642) (exclude_join p975899b674 p975899b706))) (exclude_join (exclude_join (exclude_join p975899b738 p975899b770) (exclude_join p975899b802 p975899b834)) (exclude_join (exclude_join p975899b866 p975899b898) (exclude_join p975899b930 p975899b962)))))
end A154258.PrimeMatching
