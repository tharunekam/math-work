module
prelude
public import MatchFactor

@[expose] public section
namespace A154258.PrimeMatching
theorem p976009b2 : Excludes 976009 2 34 := checked_range 976009 2 32 (by decide +kernel)
theorem p976009b34 : Excludes 976009 34 66 := checked_range 976009 34 32 (by decide +kernel)
theorem p976009b66 : Excludes 976009 66 98 := checked_range 976009 66 32 (by decide +kernel)
theorem p976009b98 : Excludes 976009 98 130 := checked_range 976009 98 32 (by decide +kernel)
theorem p976009b130 : Excludes 976009 130 162 := checked_range 976009 130 32 (by decide +kernel)
theorem p976009b162 : Excludes 976009 162 194 := checked_range 976009 162 32 (by decide +kernel)
theorem p976009b194 : Excludes 976009 194 226 := checked_range 976009 194 32 (by decide +kernel)
theorem p976009b226 : Excludes 976009 226 258 := checked_range 976009 226 32 (by decide +kernel)
theorem p976009b258 : Excludes 976009 258 290 := checked_range 976009 258 32 (by decide +kernel)
theorem p976009b290 : Excludes 976009 290 322 := checked_range 976009 290 32 (by decide +kernel)
theorem p976009b322 : Excludes 976009 322 354 := checked_range 976009 322 32 (by decide +kernel)
theorem p976009b354 : Excludes 976009 354 386 := checked_range 976009 354 32 (by decide +kernel)
theorem p976009b386 : Excludes 976009 386 418 := checked_range 976009 386 32 (by decide +kernel)
theorem p976009b418 : Excludes 976009 418 450 := checked_range 976009 418 32 (by decide +kernel)
theorem p976009b450 : Excludes 976009 450 482 := checked_range 976009 450 32 (by decide +kernel)
theorem p976009b482 : Excludes 976009 482 514 := checked_range 976009 482 32 (by decide +kernel)
theorem p976009b514 : Excludes 976009 514 546 := checked_range 976009 514 32 (by decide +kernel)
theorem p976009b546 : Excludes 976009 546 578 := checked_range 976009 546 32 (by decide +kernel)
theorem p976009b578 : Excludes 976009 578 610 := checked_range 976009 578 32 (by decide +kernel)
theorem p976009b610 : Excludes 976009 610 642 := checked_range 976009 610 32 (by decide +kernel)
theorem p976009b642 : Excludes 976009 642 674 := checked_range 976009 642 32 (by decide +kernel)
theorem p976009b674 : Excludes 976009 674 706 := checked_range 976009 674 32 (by decide +kernel)
theorem p976009b706 : Excludes 976009 706 738 := checked_range 976009 706 32 (by decide +kernel)
theorem p976009b738 : Excludes 976009 738 770 := checked_range 976009 738 32 (by decide +kernel)
theorem p976009b770 : Excludes 976009 770 802 := checked_range 976009 770 32 (by decide +kernel)
theorem p976009b802 : Excludes 976009 802 834 := checked_range 976009 802 32 (by decide +kernel)
theorem p976009b834 : Excludes 976009 834 866 := checked_range 976009 834 32 (by decide +kernel)
theorem p976009b866 : Excludes 976009 866 898 := checked_range 976009 866 32 (by decide +kernel)
theorem p976009b898 : Excludes 976009 898 930 := checked_range 976009 898 32 (by decide +kernel)
theorem p976009b930 : Excludes 976009 930 962 := checked_range 976009 930 32 (by decide +kernel)
theorem p976009b962 : Excludes 976009 962 988 := checked_range 976009 962 26 (by decide +kernel)
theorem p976009 : PrimeFactorProperty 976009 := prime_of_trial (k:=987) (by decide) (by decide) (exclude_join (exclude_join (exclude_join (exclude_join p976009b2 (exclude_join p976009b34 p976009b66)) (exclude_join (exclude_join p976009b98 p976009b130) (exclude_join p976009b162 p976009b194))) (exclude_join (exclude_join (exclude_join p976009b226 p976009b258) (exclude_join p976009b290 p976009b322)) (exclude_join (exclude_join p976009b354 p976009b386) (exclude_join p976009b418 p976009b450)))) (exclude_join (exclude_join (exclude_join (exclude_join p976009b482 p976009b514) (exclude_join p976009b546 p976009b578)) (exclude_join (exclude_join p976009b610 p976009b642) (exclude_join p976009b674 p976009b706))) (exclude_join (exclude_join (exclude_join p976009b738 p976009b770) (exclude_join p976009b802 p976009b834)) (exclude_join (exclude_join p976009b866 p976009b898) (exclude_join p976009b930 p976009b962)))))
end A154258.PrimeMatching
