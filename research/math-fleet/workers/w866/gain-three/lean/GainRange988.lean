import GainBases1013
import GainBases953

namespace W866.GainThree

open W866.SidonCrops
set_option maxRecDepth 200000
set_option maxHeartbeats 50000000

private theorem order988 : 988 ≤ capacity ((988-3)^2) :=
  capacity_of_certificate 988 (marks base991 982080 1 165 988) (by decide +kernel)

private theorem order989 : 989 ≤ capacity ((989-3)^2) :=
  capacity_of_certificate 989 (marks base991 982080 1 125 989) (by decide +kernel)

private theorem order990 : 990 ≤ capacity ((990-3)^2) :=
  capacity_of_certificate 990 (marks base991 982080 1 125 990) (by decide +kernel)

private theorem order991 : 991 ≤ capacity ((991-3)^2) :=
  capacity_of_certificate 991 (marks base991 982080 1 533 991) (by decide +kernel)

private theorem order992 : 992 ≤ capacity ((992-3)^2) :=
  capacity_of_certificate 992 (marks base997 994008 5 825 992) (by decide +kernel)

private theorem order993 : 993 ≤ capacity ((993-3)^2) :=
  capacity_of_certificate 993 (marks base997 994008 5 825 993) (by decide +kernel)

private theorem order994 : 994 ≤ capacity ((994-3)^2) :=
  capacity_of_certificate 994 (marks base997 994008 7 815 994) (by decide +kernel)

private theorem order995 : 995 ≤ capacity ((995-3)^2) :=
  capacity_of_certificate 995 (marks base997 994008 5 823 995) (by decide +kernel)

private theorem order996 : 996 ≤ capacity ((996-3)^2) :=
  capacity_of_certificate 996 (marks base997 994008 1 748 996) (by decide +kernel)

private theorem order997 : 997 ≤ capacity ((997-3)^2) :=
  capacity_of_certificate 997 (marks base997 994008 1 748 997) (by decide +kernel)

private theorem order998 : 998 ≤ capacity ((998-3)^2) :=
  capacity_of_certificate 998 (marks base1013 1026168 7 271 998) (by decide +kernel)

private theorem order999 : 999 ≤ capacity ((999-3)^2) :=
  capacity_of_certificate 999 (marks base1013 1026168 7 271 999) (by decide +kernel)

theorem range988 (m : ℕ) (hl : 988 ≤ m) (hh : m ≤ 999) :
    m ≤ capacity ((m-3)^2) := by
  by_cases e988 : m = 988
  · subst m; exact order988
  by_cases e989 : m = 989
  · subst m; exact order989
  by_cases e990 : m = 990
  · subst m; exact order990
  by_cases e991 : m = 991
  · subst m; exact order991
  by_cases e992 : m = 992
  · subst m; exact order992
  by_cases e993 : m = 993
  · subst m; exact order993
  by_cases e994 : m = 994
  · subst m; exact order994
  by_cases e995 : m = 995
  · subst m; exact order995
  by_cases e996 : m = 996
  · subst m; exact order996
  by_cases e997 : m = 997
  · subst m; exact order997
  by_cases e998 : m = 998
  · subst m; exact order998
  have e : m = 999 := by omega
  subst m
  exact order999

end W866.GainThree
