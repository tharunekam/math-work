import GainBases887

namespace W866.GainThree

open W866.SidonCrops
set_option maxRecDepth 200000
set_option maxHeartbeats 50000000

private theorem order916 : 916 ≤ capacity ((916-3)^2) :=
  capacity_of_certificate 916 (marks base919 844560 1 423 916) (by decide +kernel)

private theorem order917 : 917 ≤ capacity ((917-3)^2) :=
  capacity_of_certificate 917 (marks base919 844560 7 200 917) (by decide +kernel)

private theorem order918 : 918 ≤ capacity ((918-3)^2) :=
  capacity_of_certificate 918 (marks base919 844560 1 420 918) (by decide +kernel)

private theorem order919 : 919 ≤ capacity ((919-3)^2) :=
  capacity_of_certificate 919 (marks base919 844560 1 420 919) (by decide +kernel)

private theorem order920 : 920 ≤ capacity ((920-3)^2) :=
  capacity_of_certificate 920 (marks base929 863040 7 612 920) (by decide +kernel)

private theorem order921 : 921 ≤ capacity ((921-3)^2) :=
  capacity_of_certificate 921 (marks base929 863040 1 249 921) (by decide +kernel)

private theorem order922 : 922 ≤ capacity ((922-3)^2) :=
  capacity_of_certificate 922 (marks base929 863040 1 249 922) (by decide +kernel)

private theorem order923 : 923 ≤ capacity ((923-3)^2) :=
  capacity_of_certificate 923 (marks base929 863040 1 248 923) (by decide +kernel)

private theorem order924 : 924 ≤ capacity ((924-3)^2) :=
  capacity_of_certificate 924 (marks base929 863040 1 247 924) (by decide +kernel)

private theorem order925 : 925 ≤ capacity ((925-3)^2) :=
  capacity_of_certificate 925 (marks base929 863040 1 246 925) (by decide +kernel)

private theorem order926 : 926 ≤ capacity ((926-3)^2) :=
  capacity_of_certificate 926 (marks base929 863040 1 245 926) (by decide +kernel)

private theorem order927 : 927 ≤ capacity ((927-3)^2) :=
  capacity_of_certificate 927 (marks base929 863040 1 244 927) (by decide +kernel)

theorem range916 (m : ℕ) (hl : 916 ≤ m) (hh : m ≤ 927) :
    m ≤ capacity ((m-3)^2) := by
  by_cases e916 : m = 916
  · subst m; exact order916
  by_cases e917 : m = 917
  · subst m; exact order917
  by_cases e918 : m = 918
  · subst m; exact order918
  by_cases e919 : m = 919
  · subst m; exact order919
  by_cases e920 : m = 920
  · subst m; exact order920
  by_cases e921 : m = 921
  · subst m; exact order921
  by_cases e922 : m = 922
  · subst m; exact order922
  by_cases e923 : m = 923
  · subst m; exact order923
  by_cases e924 : m = 924
  · subst m; exact order924
  by_cases e925 : m = 925
  · subst m; exact order925
  by_cases e926 : m = 926
  · subst m; exact order926
  have e : m = 927 := by omega
  subst m
  exact order927

end W866.GainThree
