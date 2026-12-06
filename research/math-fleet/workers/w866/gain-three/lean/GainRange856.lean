import GainBases839

namespace W866.GainThree

open W866.SidonCrops
set_option maxRecDepth 200000
set_option maxHeartbeats 50000000

private theorem order856 : 856 ≤ capacity ((856-3)^2) :=
  capacity_of_certificate 856 (marks base857 734448 1 821 856) (by decide +kernel)

private theorem order857 : 857 ≤ capacity ((857-3)^2) :=
  capacity_of_certificate 857 (marks base857 734448 1 530 857) (by decide +kernel)

private theorem order858 : 858 ≤ capacity ((858-3)^2) :=
  capacity_of_certificate 858 (marks base859 737880 1 848 858) (by decide +kernel)

private theorem order859 : 859 ≤ capacity ((859-3)^2) :=
  capacity_of_certificate 859 (marks base859 737880 1 848 859) (by decide +kernel)

private theorem order860 : 860 ≤ capacity ((860-3)^2) :=
  capacity_of_certificate 860 (marks base863 744768 7 16 860) (by decide +kernel)

private theorem order861 : 861 ≤ capacity ((861-3)^2) :=
  capacity_of_certificate 861 (marks base863 744768 7 304 861) (by decide +kernel)

private theorem order862 : 862 ≤ capacity ((862-3)^2) :=
  capacity_of_certificate 862 (marks base863 744768 1 498 862) (by decide +kernel)

private theorem order863 : 863 ≤ capacity ((863-3)^2) :=
  capacity_of_certificate 863 (marks base863 744768 5 652 863) (by decide +kernel)

private theorem order864 : 864 ≤ capacity ((864-3)^2) :=
  capacity_of_certificate 864 (marks base881 776160 1 159 864) (by decide +kernel)

private theorem order865 : 865 ≤ capacity ((865-3)^2) :=
  capacity_of_certificate 865 (marks base881 776160 1 159 865) (by decide +kernel)

private theorem order866 : 866 ≤ capacity ((866-3)^2) :=
  capacity_of_certificate 866 (marks base877 769128 7 266 866) (by decide +kernel)

private theorem order867 : 867 ≤ capacity ((867-3)^2) :=
  capacity_of_certificate 867 (marks base877 769128 7 265 867) (by decide +kernel)

theorem range856 (m : ℕ) (hl : 856 ≤ m) (hh : m ≤ 867) :
    m ≤ capacity ((m-3)^2) := by
  by_cases e856 : m = 856
  · subst m; exact order856
  by_cases e857 : m = 857
  · subst m; exact order857
  by_cases e858 : m = 858
  · subst m; exact order858
  by_cases e859 : m = 859
  · subst m; exact order859
  by_cases e860 : m = 860
  · subst m; exact order860
  by_cases e861 : m = 861
  · subst m; exact order861
  by_cases e862 : m = 862
  · subst m; exact order862
  by_cases e863 : m = 863
  · subst m; exact order863
  by_cases e864 : m = 864
  · subst m; exact order864
  by_cases e865 : m = 865
  · subst m; exact order865
  by_cases e866 : m = 866
  · subst m; exact order866
  have e : m = 867 := by omega
  subst m
  exact order867

end W866.GainThree
