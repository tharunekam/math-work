import GainBases953

namespace W866.GainThree

open W866.SidonCrops
set_option maxRecDepth 200000
set_option maxHeartbeats 50000000

private theorem order964 : 964 ≤ capacity ((964-3)^2) :=
  capacity_of_certificate 964 (marks base967 935088 1 265 964) (by decide +kernel)

private theorem order965 : 965 ≤ capacity ((965-3)^2) :=
  capacity_of_certificate 965 (marks base967 935088 1 264 965) (by decide +kernel)

private theorem order966 : 966 ≤ capacity ((966-3)^2) :=
  capacity_of_certificate 966 (marks base967 935088 1 927 966) (by decide +kernel)

private theorem order967 : 967 ≤ capacity ((967-3)^2) :=
  capacity_of_certificate 967 (marks base967 935088 1 926 967) (by decide +kernel)

private theorem order968 : 968 ≤ capacity ((968-3)^2) :=
  capacity_of_certificate 968 (marks base971 942840 1 829 968) (by decide +kernel)

private theorem order969 : 969 ≤ capacity ((969-3)^2) :=
  capacity_of_certificate 969 (marks base971 942840 1 829 969) (by decide +kernel)

private theorem order970 : 970 ≤ capacity ((970-3)^2) :=
  capacity_of_certificate 970 (marks base971 942840 1 631 970) (by decide +kernel)

private theorem order971 : 971 ≤ capacity ((971-3)^2) :=
  capacity_of_certificate 971 (marks base971 942840 1 631 971) (by decide +kernel)

private theorem order972 : 972 ≤ capacity ((972-3)^2) :=
  capacity_of_certificate 972 (marks base977 954528 1 104 972) (by decide +kernel)

private theorem order973 : 973 ≤ capacity ((973-3)^2) :=
  capacity_of_certificate 973 (marks base977 954528 1 544 973) (by decide +kernel)

private theorem order974 : 974 ≤ capacity ((974-3)^2) :=
  capacity_of_certificate 974 (marks base977 954528 1 543 974) (by decide +kernel)

private theorem order975 : 975 ≤ capacity ((975-3)^2) :=
  capacity_of_certificate 975 (marks base977 954528 1 542 975) (by decide +kernel)

theorem range964 (m : ℕ) (hl : 964 ≤ m) (hh : m ≤ 975) :
    m ≤ capacity ((m-3)^2) := by
  by_cases e964 : m = 964
  · subst m; exact order964
  by_cases e965 : m = 965
  · subst m; exact order965
  by_cases e966 : m = 966
  · subst m; exact order966
  by_cases e967 : m = 967
  · subst m; exact order967
  by_cases e968 : m = 968
  · subst m; exact order968
  by_cases e969 : m = 969
  · subst m; exact order969
  by_cases e970 : m = 970
  · subst m; exact order970
  by_cases e971 : m = 971
  · subst m; exact order971
  by_cases e972 : m = 972
  · subst m; exact order972
  by_cases e973 : m = 973
  · subst m; exact order973
  by_cases e974 : m = 974
  · subst m; exact order974
  have e : m = 975 := by omega
  subst m
  exact order975

end W866.GainThree
