import GainBases839

namespace W866.GainThree

open W866.SidonCrops
set_option maxRecDepth 200000
set_option maxHeartbeats 50000000

private theorem order832 : 832 ≤ capacity ((832-3)^2) :=
  capacity_of_certificate 832 (marks base839 703920 17 44 832) (by decide +kernel)

private theorem order833 : 833 ≤ capacity ((833-3)^2) :=
  capacity_of_certificate 833 (marks base839 703920 17 43 833) (by decide +kernel)

private theorem order834 : 834 ≤ capacity ((834-3)^2) :=
  capacity_of_certificate 834 (marks base839 703920 17 42 834) (by decide +kernel)

private theorem order835 : 835 ≤ capacity ((835-3)^2) :=
  capacity_of_certificate 835 (marks base839 703920 1 268 835) (by decide +kernel)

private theorem order836 : 836 ≤ capacity ((836-3)^2) :=
  capacity_of_certificate 836 (marks base839 703920 1 408 836) (by decide +kernel)

private theorem order837 : 837 ≤ capacity ((837-3)^2) :=
  capacity_of_certificate 837 (marks base839 703920 1 598 837) (by decide +kernel)

private theorem order838 : 838 ≤ capacity ((838-3)^2) :=
  capacity_of_certificate 838 (marks base839 703920 1 278 838) (by decide +kernel)

private theorem order839 : 839 ≤ capacity ((839-3)^2) :=
  capacity_of_certificate 839 (marks base839 703920 1 277 839) (by decide +kernel)

private theorem order840 : 840 ≤ capacity ((840-3)^2) :=
  capacity_of_certificate 840 (marks base853 727608 181 176 840) (by decide +kernel)

private theorem order841 : 841 ≤ capacity ((841-3)^2) :=
  capacity_of_certificate 841 (marks base853 727608 19 735 841) (by decide +kernel)

private theorem order842 : 842 ≤ capacity ((842-3)^2) :=
  capacity_of_certificate 842 (marks base853 727608 5 164 842) (by decide +kernel)

private theorem order843 : 843 ≤ capacity ((843-3)^2) :=
  capacity_of_certificate 843 (marks base853 727608 5 161 843) (by decide +kernel)

theorem range832 (m : ℕ) (hl : 832 ≤ m) (hh : m ≤ 843) :
    m ≤ capacity ((m-3)^2) := by
  by_cases e832 : m = 832
  · subst m; exact order832
  by_cases e833 : m = 833
  · subst m; exact order833
  by_cases e834 : m = 834
  · subst m; exact order834
  by_cases e835 : m = 835
  · subst m; exact order835
  by_cases e836 : m = 836
  · subst m; exact order836
  by_cases e837 : m = 837
  · subst m; exact order837
  by_cases e838 : m = 838
  · subst m; exact order838
  by_cases e839 : m = 839
  · subst m; exact order839
  by_cases e840 : m = 840
  · subst m; exact order840
  by_cases e841 : m = 841
  · subst m; exact order841
  by_cases e842 : m = 842
  · subst m; exact order842
  have e : m = 843 := by omega
  subst m
  exact order843

end W866.GainThree
