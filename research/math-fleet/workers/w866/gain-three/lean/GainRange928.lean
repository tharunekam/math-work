import GainBases887

namespace W866.GainThree

open W866.SidonCrops
set_option maxRecDepth 200000
set_option maxHeartbeats 50000000

private theorem order928 : 928 ≤ capacity ((928-3)^2) :=
  capacity_of_certificate 928 (marks base929 863040 1 243 928) (by decide +kernel)

private theorem order929 : 929 ≤ capacity ((929-3)^2) :=
  capacity_of_certificate 929 (marks base929 863040 7 611 929) (by decide +kernel)

private theorem order930 : 930 ≤ capacity ((930-3)^2) :=
  capacity_of_certificate 930 (marks base941 885480 13 577 930) (by decide +kernel)

private theorem order931 : 931 ≤ capacity ((931-3)^2) :=
  capacity_of_certificate 931 (marks base941 885480 13 576 931) (by decide +kernel)

private theorem order932 : 932 ≤ capacity ((932-3)^2) :=
  capacity_of_certificate 932 (marks base941 885480 13 575 932) (by decide +kernel)

private theorem order933 : 933 ≤ capacity ((933-3)^2) :=
  capacity_of_certificate 933 (marks base937 877968 1 564 933) (by decide +kernel)

private theorem order934 : 934 ≤ capacity ((934-3)^2) :=
  capacity_of_certificate 934 (marks base937 877968 1 564 934) (by decide +kernel)

private theorem order935 : 935 ≤ capacity ((935-3)^2) :=
  capacity_of_certificate 935 (marks base937 877968 5 674 935) (by decide +kernel)

private theorem order936 : 936 ≤ capacity ((936-3)^2) :=
  capacity_of_certificate 936 (marks base937 877968 1 291 936) (by decide +kernel)

private theorem order937 : 937 ≤ capacity ((937-3)^2) :=
  capacity_of_certificate 937 (marks base937 877968 1 291 937) (by decide +kernel)

private theorem order938 : 938 ≤ capacity ((938-3)^2) :=
  capacity_of_certificate 938 (marks base941 885480 7 149 938) (by decide +kernel)

private theorem order939 : 939 ≤ capacity ((939-3)^2) :=
  capacity_of_certificate 939 (marks base941 885480 1 857 939) (by decide +kernel)

theorem range928 (m : ℕ) (hl : 928 ≤ m) (hh : m ≤ 939) :
    m ≤ capacity ((m-3)^2) := by
  by_cases e928 : m = 928
  · subst m; exact order928
  by_cases e929 : m = 929
  · subst m; exact order929
  by_cases e930 : m = 930
  · subst m; exact order930
  by_cases e931 : m = 931
  · subst m; exact order931
  by_cases e932 : m = 932
  · subst m; exact order932
  by_cases e933 : m = 933
  · subst m; exact order933
  by_cases e934 : m = 934
  · subst m; exact order934
  by_cases e935 : m = 935
  · subst m; exact order935
  by_cases e936 : m = 936
  · subst m; exact order936
  by_cases e937 : m = 937
  · subst m; exact order937
  by_cases e938 : m = 938
  · subst m; exact order938
  have e : m = 939 := by omega
  subst m
  exact order939

end W866.GainThree
