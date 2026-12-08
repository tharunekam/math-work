module
prelude
public import MatchFactor

@[expose] public section
namespace A154258.PrimeMatching
theorem p974891b2 : Excludes 974891 2 34 := checked_range 974891 2 32 (by decide +kernel)
theorem p974891b34 : Excludes 974891 34 66 := checked_range 974891 34 32 (by decide +kernel)
theorem p974891b66 : Excludes 974891 66 98 := checked_range 974891 66 32 (by decide +kernel)
theorem p974891b98 : Excludes 974891 98 130 := checked_range 974891 98 32 (by decide +kernel)
theorem p974891b130 : Excludes 974891 130 162 := checked_range 974891 130 32 (by decide +kernel)
theorem p974891b162 : Excludes 974891 162 194 := checked_range 974891 162 32 (by decide +kernel)
theorem p974891b194 : Excludes 974891 194 226 := checked_range 974891 194 32 (by decide +kernel)
theorem p974891b226 : Excludes 974891 226 258 := checked_range 974891 226 32 (by decide +kernel)
theorem p974891b258 : Excludes 974891 258 290 := checked_range 974891 258 32 (by decide +kernel)
theorem p974891b290 : Excludes 974891 290 322 := checked_range 974891 290 32 (by decide +kernel)
theorem p974891b322 : Excludes 974891 322 354 := checked_range 974891 322 32 (by decide +kernel)
theorem p974891b354 : Excludes 974891 354 386 := checked_range 974891 354 32 (by decide +kernel)
theorem p974891b386 : Excludes 974891 386 418 := checked_range 974891 386 32 (by decide +kernel)
theorem p974891b418 : Excludes 974891 418 450 := checked_range 974891 418 32 (by decide +kernel)
theorem p974891b450 : Excludes 974891 450 482 := checked_range 974891 450 32 (by decide +kernel)
theorem p974891b482 : Excludes 974891 482 514 := checked_range 974891 482 32 (by decide +kernel)
theorem p974891b514 : Excludes 974891 514 546 := checked_range 974891 514 32 (by decide +kernel)
theorem p974891b546 : Excludes 974891 546 578 := checked_range 974891 546 32 (by decide +kernel)
theorem p974891b578 : Excludes 974891 578 610 := checked_range 974891 578 32 (by decide +kernel)
theorem p974891b610 : Excludes 974891 610 642 := checked_range 974891 610 32 (by decide +kernel)
theorem p974891b642 : Excludes 974891 642 674 := checked_range 974891 642 32 (by decide +kernel)
theorem p974891b674 : Excludes 974891 674 706 := checked_range 974891 674 32 (by decide +kernel)
theorem p974891b706 : Excludes 974891 706 738 := checked_range 974891 706 32 (by decide +kernel)
theorem p974891b738 : Excludes 974891 738 770 := checked_range 974891 738 32 (by decide +kernel)
theorem p974891b770 : Excludes 974891 770 802 := checked_range 974891 770 32 (by decide +kernel)
theorem p974891b802 : Excludes 974891 802 834 := checked_range 974891 802 32 (by decide +kernel)
theorem p974891b834 : Excludes 974891 834 866 := checked_range 974891 834 32 (by decide +kernel)
theorem p974891b866 : Excludes 974891 866 898 := checked_range 974891 866 32 (by decide +kernel)
theorem p974891b898 : Excludes 974891 898 930 := checked_range 974891 898 32 (by decide +kernel)
theorem p974891b930 : Excludes 974891 930 962 := checked_range 974891 930 32 (by decide +kernel)
theorem p974891b962 : Excludes 974891 962 988 := checked_range 974891 962 26 (by decide +kernel)
theorem p974891 : PrimeFactorProperty 974891 := prime_of_trial (k:=987) (by decide) (by decide) (exclude_join (exclude_join (exclude_join (exclude_join p974891b2 (exclude_join p974891b34 p974891b66)) (exclude_join (exclude_join p974891b98 p974891b130) (exclude_join p974891b162 p974891b194))) (exclude_join (exclude_join (exclude_join p974891b226 p974891b258) (exclude_join p974891b290 p974891b322)) (exclude_join (exclude_join p974891b354 p974891b386) (exclude_join p974891b418 p974891b450)))) (exclude_join (exclude_join (exclude_join (exclude_join p974891b482 p974891b514) (exclude_join p974891b546 p974891b578)) (exclude_join (exclude_join p974891b610 p974891b642) (exclude_join p974891b674 p974891b706))) (exclude_join (exclude_join (exclude_join p974891b738 p974891b770) (exclude_join p974891b802 p974891b834)) (exclude_join (exclude_join p974891b866 p974891b898) (exclude_join p974891b930 p974891b962)))))
end A154258.PrimeMatching
