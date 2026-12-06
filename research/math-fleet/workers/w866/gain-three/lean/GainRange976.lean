import GainBases953

namespace W866.GainThree

open W866.SidonCrops
set_option maxRecDepth 200000
set_option maxHeartbeats 50000000

private theorem order976 : 976 ≤ capacity ((976-3)^2) :=
  capacity_of_certificate 976 (marks base977 954528 1 1 976) (by decide +kernel)

private theorem order977 : 977 ≤ capacity ((977-3)^2) :=
  capacity_of_certificate 977 (marks base977 954528 1 1 977) (by decide +kernel)

private theorem order978 : 978 ≤ capacity ((978-3)^2) :=
  capacity_of_certificate 978 (marks base983 966288 1 157 978) (by decide +kernel)

private theorem order979 : 979 ≤ capacity ((979-3)^2) :=
  capacity_of_certificate 979 (marks base983 966288 1 156 979) (by decide +kernel)

private theorem order980 : 980 ≤ capacity ((980-3)^2) :=
  capacity_of_certificate 980 (marks base983 966288 1 155 980) (by decide +kernel)

private theorem order981 : 981 ≤ capacity ((981-3)^2) :=
  capacity_of_certificate 981 (marks base983 966288 1 154 981) (by decide +kernel)

private theorem order982 : 982 ≤ capacity ((982-3)^2) :=
  capacity_of_certificate 982 (marks base983 966288 1 153 982) (by decide +kernel)

private theorem order983 : 983 ≤ capacity ((983-3)^2) :=
  capacity_of_certificate 983 (marks base983 966288 1 152 983) (by decide +kernel)

private theorem order984 : 984 ≤ capacity ((984-3)^2) :=
  capacity_of_certificate 984 (marks base991 982080 7 230 984) (by decide +kernel)

private theorem order985 : 985 ≤ capacity ((985-3)^2) :=
  capacity_of_certificate 985 (marks base991 982080 7 230 985) (by decide +kernel)

private theorem order986 : 986 ≤ capacity ((986-3)^2) :=
  capacity_of_certificate 986 (marks base991 982080 13 863 986) (by decide +kernel)

private theorem order987 : 987 ≤ capacity ((987-3)^2) :=
  capacity_of_certificate 987 (marks base997 994008 11 38 987) (by decide +kernel)

theorem range976 (m : ℕ) (hl : 976 ≤ m) (hh : m ≤ 987) :
    m ≤ capacity ((m-3)^2) := by
  by_cases e976 : m = 976
  · subst m; exact order976
  by_cases e977 : m = 977
  · subst m; exact order977
  by_cases e978 : m = 978
  · subst m; exact order978
  by_cases e979 : m = 979
  · subst m; exact order979
  by_cases e980 : m = 980
  · subst m; exact order980
  by_cases e981 : m = 981
  · subst m; exact order981
  by_cases e982 : m = 982
  · subst m; exact order982
  by_cases e983 : m = 983
  · subst m; exact order983
  by_cases e984 : m = 984
  · subst m; exact order984
  by_cases e985 : m = 985
  · subst m; exact order985
  by_cases e986 : m = 986
  · subst m; exact order986
  have e : m = 987 := by omega
  subst m
  exact order987

end W866.GainThree
