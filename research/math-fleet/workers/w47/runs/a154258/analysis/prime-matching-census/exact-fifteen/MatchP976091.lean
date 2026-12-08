module
prelude
public import MatchFactor

@[expose] public section
namespace A154258.PrimeMatching
theorem p976091b2 : Excludes 976091 2 34 := checked_range 976091 2 32 (by decide +kernel)
theorem p976091b34 : Excludes 976091 34 66 := checked_range 976091 34 32 (by decide +kernel)
theorem p976091b66 : Excludes 976091 66 98 := checked_range 976091 66 32 (by decide +kernel)
theorem p976091b98 : Excludes 976091 98 130 := checked_range 976091 98 32 (by decide +kernel)
theorem p976091b130 : Excludes 976091 130 162 := checked_range 976091 130 32 (by decide +kernel)
theorem p976091b162 : Excludes 976091 162 194 := checked_range 976091 162 32 (by decide +kernel)
theorem p976091b194 : Excludes 976091 194 226 := checked_range 976091 194 32 (by decide +kernel)
theorem p976091b226 : Excludes 976091 226 258 := checked_range 976091 226 32 (by decide +kernel)
theorem p976091b258 : Excludes 976091 258 290 := checked_range 976091 258 32 (by decide +kernel)
theorem p976091b290 : Excludes 976091 290 322 := checked_range 976091 290 32 (by decide +kernel)
theorem p976091b322 : Excludes 976091 322 354 := checked_range 976091 322 32 (by decide +kernel)
theorem p976091b354 : Excludes 976091 354 386 := checked_range 976091 354 32 (by decide +kernel)
theorem p976091b386 : Excludes 976091 386 418 := checked_range 976091 386 32 (by decide +kernel)
theorem p976091b418 : Excludes 976091 418 450 := checked_range 976091 418 32 (by decide +kernel)
theorem p976091b450 : Excludes 976091 450 482 := checked_range 976091 450 32 (by decide +kernel)
theorem p976091b482 : Excludes 976091 482 514 := checked_range 976091 482 32 (by decide +kernel)
theorem p976091b514 : Excludes 976091 514 546 := checked_range 976091 514 32 (by decide +kernel)
theorem p976091b546 : Excludes 976091 546 578 := checked_range 976091 546 32 (by decide +kernel)
theorem p976091b578 : Excludes 976091 578 610 := checked_range 976091 578 32 (by decide +kernel)
theorem p976091b610 : Excludes 976091 610 642 := checked_range 976091 610 32 (by decide +kernel)
theorem p976091b642 : Excludes 976091 642 674 := checked_range 976091 642 32 (by decide +kernel)
theorem p976091b674 : Excludes 976091 674 706 := checked_range 976091 674 32 (by decide +kernel)
theorem p976091b706 : Excludes 976091 706 738 := checked_range 976091 706 32 (by decide +kernel)
theorem p976091b738 : Excludes 976091 738 770 := checked_range 976091 738 32 (by decide +kernel)
theorem p976091b770 : Excludes 976091 770 802 := checked_range 976091 770 32 (by decide +kernel)
theorem p976091b802 : Excludes 976091 802 834 := checked_range 976091 802 32 (by decide +kernel)
theorem p976091b834 : Excludes 976091 834 866 := checked_range 976091 834 32 (by decide +kernel)
theorem p976091b866 : Excludes 976091 866 898 := checked_range 976091 866 32 (by decide +kernel)
theorem p976091b898 : Excludes 976091 898 930 := checked_range 976091 898 32 (by decide +kernel)
theorem p976091b930 : Excludes 976091 930 962 := checked_range 976091 930 32 (by decide +kernel)
theorem p976091b962 : Excludes 976091 962 988 := checked_range 976091 962 26 (by decide +kernel)
theorem p976091 : PrimeFactorProperty 976091 := prime_of_trial (k:=987) (by decide) (by decide) (exclude_join (exclude_join (exclude_join (exclude_join p976091b2 (exclude_join p976091b34 p976091b66)) (exclude_join (exclude_join p976091b98 p976091b130) (exclude_join p976091b162 p976091b194))) (exclude_join (exclude_join (exclude_join p976091b226 p976091b258) (exclude_join p976091b290 p976091b322)) (exclude_join (exclude_join p976091b354 p976091b386) (exclude_join p976091b418 p976091b450)))) (exclude_join (exclude_join (exclude_join (exclude_join p976091b482 p976091b514) (exclude_join p976091b546 p976091b578)) (exclude_join (exclude_join p976091b610 p976091b642) (exclude_join p976091b674 p976091b706))) (exclude_join (exclude_join (exclude_join p976091b738 p976091b770) (exclude_join p976091b802 p976091b834)) (exclude_join (exclude_join p976091b866 p976091b898) (exclude_join p976091b930 p976091b962)))))
end A154258.PrimeMatching
