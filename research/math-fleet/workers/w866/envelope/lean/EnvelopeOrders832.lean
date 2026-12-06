import EnvelopeBases112

namespace W866.RulerEnvelope

open W866.SidonCrops

set_option maxRecDepth 200000
set_option maxHeartbeats 50000000

private theorem order832 : 832 ≤ capacity ((832 - gainAt 832) ^ 2) :=
  order_of_certificate (m := 832) (gain := gainAt 832) (xs := marks baseBose839 703920 17 44 832) (by decide +kernel)

private theorem order833 : 833 ≤ capacity ((833 - gainAt 833) ^ 2) :=
  order_of_certificate (m := 833) (gain := gainAt 833) (xs := marks baseBose839 703920 17 43 833) (by decide +kernel)

private theorem order834 : 834 ≤ capacity ((834 - gainAt 834) ^ 2) :=
  order_of_certificate (m := 834) (gain := gainAt 834) (xs := marks baseBose839 703920 17 42 834) (by decide +kernel)

private theorem order835 : 835 ≤ capacity ((835 - gainAt 835) ^ 2) :=
  order_of_certificate (m := 835) (gain := gainAt 835) (xs := marks baseBose839 703920 17 41 835) (by decide +kernel)

private theorem order836 : 836 ≤ capacity ((836 - gainAt 836) ^ 2) :=
  order_of_certificate (m := 836) (gain := gainAt 836) (xs := marks baseBose839 703920 17 40 836) (by decide +kernel)

private theorem order837 : 837 ≤ capacity ((837 - gainAt 837) ^ 2) :=
  order_of_certificate (m := 837) (gain := gainAt 837) (xs := marks baseBose839 703920 17 39 837) (by decide +kernel)

private theorem order838 : 838 ≤ capacity ((838 - gainAt 838) ^ 2) :=
  order_of_certificate (m := 838) (gain := gainAt 838) (xs := marks baseBose839 703920 17 39 838) (by decide +kernel)

private theorem order839 : 839 ≤ capacity ((839 - gainAt 839) ^ 2) :=
  order_of_certificate (m := 839) (gain := gainAt 839) (xs := marks baseBose839 703920 143 65 839) (by decide +kernel)

private theorem order840 : 840 ≤ capacity ((840 - gainAt 840) ^ 2) :=
  order_of_certificate (m := 840) (gain := gainAt 840) (xs := marks baseBose853 727608 2015 399 840) (by decide +kernel)

private theorem order841 : 841 ≤ capacity ((841 - gainAt 841) ^ 2) :=
  order_of_certificate (m := 841) (gain := gainAt 841) (xs := marks baseBose853 727608 2015 395 841) (by decide +kernel)

private theorem order842 : 842 ≤ capacity ((842 - gainAt 842) ^ 2) :=
  order_of_certificate (m := 842) (gain := gainAt 842) (xs := marks baseBose853 727608 913 155 842) (by decide +kernel)

private theorem order843 : 843 ≤ capacity ((843 - gainAt 843) ^ 2) :=
  order_of_certificate (m := 843) (gain := gainAt 843) (xs := marks baseBose853 727608 181 176 843) (by decide +kernel)

theorem range832 (m : ℕ) (hl : 832 ≤ m) (hh : m ≤ 843) :
    m ≤ capacity ((m - gainAt m) ^ 2) := by
  by_cases eq832 : m = 832
  · subst m; exact order832
  by_cases eq833 : m = 833
  · subst m; exact order833
  by_cases eq834 : m = 834
  · subst m; exact order834
  by_cases eq835 : m = 835
  · subst m; exact order835
  by_cases eq836 : m = 836
  · subst m; exact order836
  by_cases eq837 : m = 837
  · subst m; exact order837
  by_cases eq838 : m = 838
  · subst m; exact order838
  by_cases eq839 : m = 839
  · subst m; exact order839
  by_cases eq840 : m = 840
  · subst m; exact order840
  by_cases eq841 : m = 841
  · subst m; exact order841
  by_cases eq842 : m = 842
  · subst m; exact order842
  have eq : m = 843 := by omega
  subst m
  exact order843

end W866.RulerEnvelope
