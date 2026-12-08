module
prelude
public import MatchFactor

@[expose] public section
namespace A154258.PrimeMatching
theorem p976033b2 : Excludes 976033 2 34 := checked_range 976033 2 32 (by decide +kernel)
theorem p976033b34 : Excludes 976033 34 66 := checked_range 976033 34 32 (by decide +kernel)
theorem p976033b66 : Excludes 976033 66 98 := checked_range 976033 66 32 (by decide +kernel)
theorem p976033b98 : Excludes 976033 98 130 := checked_range 976033 98 32 (by decide +kernel)
theorem p976033b130 : Excludes 976033 130 162 := checked_range 976033 130 32 (by decide +kernel)
theorem p976033b162 : Excludes 976033 162 194 := checked_range 976033 162 32 (by decide +kernel)
theorem p976033b194 : Excludes 976033 194 226 := checked_range 976033 194 32 (by decide +kernel)
theorem p976033b226 : Excludes 976033 226 258 := checked_range 976033 226 32 (by decide +kernel)
theorem p976033b258 : Excludes 976033 258 290 := checked_range 976033 258 32 (by decide +kernel)
theorem p976033b290 : Excludes 976033 290 322 := checked_range 976033 290 32 (by decide +kernel)
theorem p976033b322 : Excludes 976033 322 354 := checked_range 976033 322 32 (by decide +kernel)
theorem p976033b354 : Excludes 976033 354 386 := checked_range 976033 354 32 (by decide +kernel)
theorem p976033b386 : Excludes 976033 386 418 := checked_range 976033 386 32 (by decide +kernel)
theorem p976033b418 : Excludes 976033 418 450 := checked_range 976033 418 32 (by decide +kernel)
theorem p976033b450 : Excludes 976033 450 482 := checked_range 976033 450 32 (by decide +kernel)
theorem p976033b482 : Excludes 976033 482 514 := checked_range 976033 482 32 (by decide +kernel)
theorem p976033b514 : Excludes 976033 514 546 := checked_range 976033 514 32 (by decide +kernel)
theorem p976033b546 : Excludes 976033 546 578 := checked_range 976033 546 32 (by decide +kernel)
theorem p976033b578 : Excludes 976033 578 610 := checked_range 976033 578 32 (by decide +kernel)
theorem p976033b610 : Excludes 976033 610 642 := checked_range 976033 610 32 (by decide +kernel)
theorem p976033b642 : Excludes 976033 642 674 := checked_range 976033 642 32 (by decide +kernel)
theorem p976033b674 : Excludes 976033 674 706 := checked_range 976033 674 32 (by decide +kernel)
theorem p976033b706 : Excludes 976033 706 738 := checked_range 976033 706 32 (by decide +kernel)
theorem p976033b738 : Excludes 976033 738 770 := checked_range 976033 738 32 (by decide +kernel)
theorem p976033b770 : Excludes 976033 770 802 := checked_range 976033 770 32 (by decide +kernel)
theorem p976033b802 : Excludes 976033 802 834 := checked_range 976033 802 32 (by decide +kernel)
theorem p976033b834 : Excludes 976033 834 866 := checked_range 976033 834 32 (by decide +kernel)
theorem p976033b866 : Excludes 976033 866 898 := checked_range 976033 866 32 (by decide +kernel)
theorem p976033b898 : Excludes 976033 898 930 := checked_range 976033 898 32 (by decide +kernel)
theorem p976033b930 : Excludes 976033 930 962 := checked_range 976033 930 32 (by decide +kernel)
theorem p976033b962 : Excludes 976033 962 988 := checked_range 976033 962 26 (by decide +kernel)
theorem p976033 : PrimeFactorProperty 976033 := prime_of_trial (k:=987) (by decide) (by decide) (exclude_join (exclude_join (exclude_join (exclude_join p976033b2 (exclude_join p976033b34 p976033b66)) (exclude_join (exclude_join p976033b98 p976033b130) (exclude_join p976033b162 p976033b194))) (exclude_join (exclude_join (exclude_join p976033b226 p976033b258) (exclude_join p976033b290 p976033b322)) (exclude_join (exclude_join p976033b354 p976033b386) (exclude_join p976033b418 p976033b450)))) (exclude_join (exclude_join (exclude_join (exclude_join p976033b482 p976033b514) (exclude_join p976033b546 p976033b578)) (exclude_join (exclude_join p976033b610 p976033b642) (exclude_join p976033b674 p976033b706))) (exclude_join (exclude_join (exclude_join p976033b738 p976033b770) (exclude_join p976033b802 p976033b834)) (exclude_join (exclude_join p976033b866 p976033b898) (exclude_join p976033b930 p976033b962)))))
end A154258.PrimeMatching
