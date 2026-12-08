module
prelude
public import MatchFactor

@[expose] public section
namespace A154258.PrimeMatching
theorem p919229b2 : Excludes 919229 2 34 := checked_range 919229 2 32 (by decide +kernel)
theorem p919229b34 : Excludes 919229 34 66 := checked_range 919229 34 32 (by decide +kernel)
theorem p919229b66 : Excludes 919229 66 98 := checked_range 919229 66 32 (by decide +kernel)
theorem p919229b98 : Excludes 919229 98 130 := checked_range 919229 98 32 (by decide +kernel)
theorem p919229b130 : Excludes 919229 130 162 := checked_range 919229 130 32 (by decide +kernel)
theorem p919229b162 : Excludes 919229 162 194 := checked_range 919229 162 32 (by decide +kernel)
theorem p919229b194 : Excludes 919229 194 226 := checked_range 919229 194 32 (by decide +kernel)
theorem p919229b226 : Excludes 919229 226 258 := checked_range 919229 226 32 (by decide +kernel)
theorem p919229b258 : Excludes 919229 258 290 := checked_range 919229 258 32 (by decide +kernel)
theorem p919229b290 : Excludes 919229 290 322 := checked_range 919229 290 32 (by decide +kernel)
theorem p919229b322 : Excludes 919229 322 354 := checked_range 919229 322 32 (by decide +kernel)
theorem p919229b354 : Excludes 919229 354 386 := checked_range 919229 354 32 (by decide +kernel)
theorem p919229b386 : Excludes 919229 386 418 := checked_range 919229 386 32 (by decide +kernel)
theorem p919229b418 : Excludes 919229 418 450 := checked_range 919229 418 32 (by decide +kernel)
theorem p919229b450 : Excludes 919229 450 482 := checked_range 919229 450 32 (by decide +kernel)
theorem p919229b482 : Excludes 919229 482 514 := checked_range 919229 482 32 (by decide +kernel)
theorem p919229b514 : Excludes 919229 514 546 := checked_range 919229 514 32 (by decide +kernel)
theorem p919229b546 : Excludes 919229 546 578 := checked_range 919229 546 32 (by decide +kernel)
theorem p919229b578 : Excludes 919229 578 610 := checked_range 919229 578 32 (by decide +kernel)
theorem p919229b610 : Excludes 919229 610 642 := checked_range 919229 610 32 (by decide +kernel)
theorem p919229b642 : Excludes 919229 642 674 := checked_range 919229 642 32 (by decide +kernel)
theorem p919229b674 : Excludes 919229 674 706 := checked_range 919229 674 32 (by decide +kernel)
theorem p919229b706 : Excludes 919229 706 738 := checked_range 919229 706 32 (by decide +kernel)
theorem p919229b738 : Excludes 919229 738 770 := checked_range 919229 738 32 (by decide +kernel)
theorem p919229b770 : Excludes 919229 770 802 := checked_range 919229 770 32 (by decide +kernel)
theorem p919229b802 : Excludes 919229 802 834 := checked_range 919229 802 32 (by decide +kernel)
theorem p919229b834 : Excludes 919229 834 866 := checked_range 919229 834 32 (by decide +kernel)
theorem p919229b866 : Excludes 919229 866 898 := checked_range 919229 866 32 (by decide +kernel)
theorem p919229b898 : Excludes 919229 898 930 := checked_range 919229 898 32 (by decide +kernel)
theorem p919229b930 : Excludes 919229 930 959 := checked_range 919229 930 29 (by decide +kernel)
theorem p919229 : PrimeFactorProperty 919229 := prime_of_trial (k:=958) (by decide) (by decide) (exclude_join (exclude_join (exclude_join (exclude_join p919229b2 (exclude_join p919229b34 p919229b66)) (exclude_join (exclude_join p919229b98 p919229b130) (exclude_join p919229b162 p919229b194))) (exclude_join (exclude_join (exclude_join p919229b226 p919229b258) (exclude_join p919229b290 p919229b322)) (exclude_join (exclude_join p919229b354 p919229b386) (exclude_join p919229b418 p919229b450)))) (exclude_join (exclude_join (exclude_join p919229b482 (exclude_join p919229b514 p919229b546)) (exclude_join (exclude_join p919229b578 p919229b610) (exclude_join p919229b642 p919229b674))) (exclude_join (exclude_join (exclude_join p919229b706 p919229b738) (exclude_join p919229b770 p919229b802)) (exclude_join (exclude_join p919229b834 p919229b866) (exclude_join p919229b898 p919229b930)))))
end A154258.PrimeMatching
