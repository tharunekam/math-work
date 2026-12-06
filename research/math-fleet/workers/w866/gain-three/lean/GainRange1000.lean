import GainBases1013
import GainBases953

namespace W866.GainThree

open W866.SidonCrops
set_option maxRecDepth 200000
set_option maxHeartbeats 50000000

private theorem order1000 : 1000 ≤ capacity ((1000-3)^2) :=
  capacity_of_certificate 1000 (marks base1013 1026168 7 271 1000) (by decide +kernel)

private theorem order1001 : 1001 ≤ capacity ((1001-3)^2) :=
  capacity_of_certificate 1001 (marks base1013 1026168 7 271 1001) (by decide +kernel)

private theorem order1002 : 1002 ≤ capacity ((1002-3)^2) :=
  capacity_of_certificate 1002 (marks base1021 1042440 1 783 1002) (by decide +kernel)

private theorem order1003 : 1003 ≤ capacity ((1003-3)^2) :=
  capacity_of_certificate 1003 (marks base1013 1026168 7 268 1003) (by decide +kernel)

private theorem order1004 : 1004 ≤ capacity ((1004-3)^2) :=
  capacity_of_certificate 1004 (marks base1013 1026168 7 267 1004) (by decide +kernel)

private theorem order1005 : 1005 ≤ capacity ((1005-3)^2) :=
  capacity_of_certificate 1005 (marks base1013 1026168 7 266 1005) (by decide +kernel)

private theorem order1006 : 1006 ≤ capacity ((1006-3)^2) :=
  capacity_of_certificate 1006 (marks base1013 1026168 7 262 1006) (by decide +kernel)

private theorem order1007 : 1007 ≤ capacity ((1007-3)^2) :=
  capacity_of_certificate 1007 (marks base1021 1042440 1 783 1007) (by decide +kernel)

private theorem order1008 : 1008 ≤ capacity ((1008-3)^2) :=
  capacity_of_certificate 1008 (marks base1009 1018080 1 423 1008) (by decide +kernel)

private theorem order1009 : 1009 ≤ capacity ((1009-3)^2) :=
  capacity_of_certificate 1009 (marks base1009 1018080 1 422 1009) (by decide +kernel)

private theorem order1010 : 1010 ≤ capacity ((1010-3)^2) :=
  capacity_of_certificate 1010 (marks base1013 1026168 1 362 1010) (by decide +kernel)

private theorem order1011 : 1011 ≤ capacity ((1011-3)^2) :=
  capacity_of_certificate 1011 (marks base1013 1026168 1 362 1011) (by decide +kernel)

theorem range1000 (m : ℕ) (hl : 1000 ≤ m) (hh : m ≤ 1011) :
    m ≤ capacity ((m-3)^2) := by
  by_cases e1000 : m = 1000
  · subst m; exact order1000
  by_cases e1001 : m = 1001
  · subst m; exact order1001
  by_cases e1002 : m = 1002
  · subst m; exact order1002
  by_cases e1003 : m = 1003
  · subst m; exact order1003
  by_cases e1004 : m = 1004
  · subst m; exact order1004
  by_cases e1005 : m = 1005
  · subst m; exact order1005
  by_cases e1006 : m = 1006
  · subst m; exact order1006
  by_cases e1007 : m = 1007
  · subst m; exact order1007
  by_cases e1008 : m = 1008
  · subst m; exact order1008
  by_cases e1009 : m = 1009
  · subst m; exact order1009
  by_cases e1010 : m = 1010
  · subst m; exact order1010
  have e : m = 1011 := by omega
  subst m
  exact order1011

end W866.GainThree
