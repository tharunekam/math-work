module
prelude
public import MatchFactor

@[expose] public section
namespace A154258.PrimeMatching
theorem p968173b2 : Excludes 968173 2 34 := checked_range 968173 2 32 (by decide +kernel)
theorem p968173b34 : Excludes 968173 34 66 := checked_range 968173 34 32 (by decide +kernel)
theorem p968173b66 : Excludes 968173 66 98 := checked_range 968173 66 32 (by decide +kernel)
theorem p968173b98 : Excludes 968173 98 130 := checked_range 968173 98 32 (by decide +kernel)
theorem p968173b130 : Excludes 968173 130 162 := checked_range 968173 130 32 (by decide +kernel)
theorem p968173b162 : Excludes 968173 162 194 := checked_range 968173 162 32 (by decide +kernel)
theorem p968173b194 : Excludes 968173 194 226 := checked_range 968173 194 32 (by decide +kernel)
theorem p968173b226 : Excludes 968173 226 258 := checked_range 968173 226 32 (by decide +kernel)
theorem p968173b258 : Excludes 968173 258 290 := checked_range 968173 258 32 (by decide +kernel)
theorem p968173b290 : Excludes 968173 290 322 := checked_range 968173 290 32 (by decide +kernel)
theorem p968173b322 : Excludes 968173 322 354 := checked_range 968173 322 32 (by decide +kernel)
theorem p968173b354 : Excludes 968173 354 386 := checked_range 968173 354 32 (by decide +kernel)
theorem p968173b386 : Excludes 968173 386 418 := checked_range 968173 386 32 (by decide +kernel)
theorem p968173b418 : Excludes 968173 418 450 := checked_range 968173 418 32 (by decide +kernel)
theorem p968173b450 : Excludes 968173 450 482 := checked_range 968173 450 32 (by decide +kernel)
theorem p968173b482 : Excludes 968173 482 514 := checked_range 968173 482 32 (by decide +kernel)
theorem p968173b514 : Excludes 968173 514 546 := checked_range 968173 514 32 (by decide +kernel)
theorem p968173b546 : Excludes 968173 546 578 := checked_range 968173 546 32 (by decide +kernel)
theorem p968173b578 : Excludes 968173 578 610 := checked_range 968173 578 32 (by decide +kernel)
theorem p968173b610 : Excludes 968173 610 642 := checked_range 968173 610 32 (by decide +kernel)
theorem p968173b642 : Excludes 968173 642 674 := checked_range 968173 642 32 (by decide +kernel)
theorem p968173b674 : Excludes 968173 674 706 := checked_range 968173 674 32 (by decide +kernel)
theorem p968173b706 : Excludes 968173 706 738 := checked_range 968173 706 32 (by decide +kernel)
theorem p968173b738 : Excludes 968173 738 770 := checked_range 968173 738 32 (by decide +kernel)
theorem p968173b770 : Excludes 968173 770 802 := checked_range 968173 770 32 (by decide +kernel)
theorem p968173b802 : Excludes 968173 802 834 := checked_range 968173 802 32 (by decide +kernel)
theorem p968173b834 : Excludes 968173 834 866 := checked_range 968173 834 32 (by decide +kernel)
theorem p968173b866 : Excludes 968173 866 898 := checked_range 968173 866 32 (by decide +kernel)
theorem p968173b898 : Excludes 968173 898 930 := checked_range 968173 898 32 (by decide +kernel)
theorem p968173b930 : Excludes 968173 930 962 := checked_range 968173 930 32 (by decide +kernel)
theorem p968173b962 : Excludes 968173 962 984 := checked_range 968173 962 22 (by decide +kernel)
theorem p968173 : PrimeFactorProperty 968173 := prime_of_trial (k:=983) (by decide) (by decide) (exclude_join (exclude_join (exclude_join (exclude_join p968173b2 (exclude_join p968173b34 p968173b66)) (exclude_join (exclude_join p968173b98 p968173b130) (exclude_join p968173b162 p968173b194))) (exclude_join (exclude_join (exclude_join p968173b226 p968173b258) (exclude_join p968173b290 p968173b322)) (exclude_join (exclude_join p968173b354 p968173b386) (exclude_join p968173b418 p968173b450)))) (exclude_join (exclude_join (exclude_join (exclude_join p968173b482 p968173b514) (exclude_join p968173b546 p968173b578)) (exclude_join (exclude_join p968173b610 p968173b642) (exclude_join p968173b674 p968173b706))) (exclude_join (exclude_join (exclude_join p968173b738 p968173b770) (exclude_join p968173b802 p968173b834)) (exclude_join (exclude_join p968173b866 p968173b898) (exclude_join p968173b930 p968173b962)))))
end A154258.PrimeMatching
