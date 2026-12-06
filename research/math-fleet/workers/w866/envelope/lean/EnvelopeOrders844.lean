import EnvelopeBases112

namespace W866.RulerEnvelope

open W866.SidonCrops

set_option maxRecDepth 200000
set_option maxHeartbeats 50000000

private theorem order844 : 844 ≤ capacity ((844 - gainAt 844) ^ 2) :=
  order_of_certificate (m := 844) (gain := gainAt 844) (xs := marks baseBose853 727608 181 176 844) (by decide +kernel)

private theorem order845 : 845 ≤ capacity ((845 - gainAt 845) ^ 2) :=
  order_of_certificate (m := 845) (gain := gainAt 845) (xs := marks baseBose853 727608 253 473 845) (by decide +kernel)

private theorem order846 : 846 ≤ capacity ((846 - gainAt 846) ^ 2) :=
  order_of_certificate (m := 846) (gain := gainAt 846) (xs := marks baseBose853 727608 5 160 846) (by decide +kernel)

private theorem order847 : 847 ≤ capacity ((847 - gainAt 847) ^ 2) :=
  order_of_certificate (m := 847) (gain := gainAt 847) (xs := marks baseBose853 727608 5 159 847) (by decide +kernel)

private theorem order848 : 848 ≤ capacity ((848 - gainAt 848) ^ 2) :=
  order_of_certificate (m := 848) (gain := gainAt 848) (xs := marks baseBose853 727608 5 158 848) (by decide +kernel)

private theorem order849 : 849 ≤ capacity ((849 - gainAt 849) ^ 2) :=
  order_of_certificate (m := 849) (gain := gainAt 849) (xs := marks baseBose853 727608 5 157 849) (by decide +kernel)

private theorem order850 : 850 ≤ capacity ((850 - gainAt 850) ^ 2) :=
  order_of_certificate (m := 850) (gain := gainAt 850) (xs := marks baseBose853 727608 5 158 850) (by decide +kernel)

private theorem order851 : 851 ≤ capacity ((851 - gainAt 851) ^ 2) :=
  order_of_certificate (m := 851) (gain := gainAt 851) (xs := marks baseBose853 727608 5 157 851) (by decide +kernel)

private theorem order852 : 852 ≤ capacity ((852 - gainAt 852) ^ 2) :=
  order_of_certificate (m := 852) (gain := gainAt 852) (xs := marks baseBose859 737880 47 789 852) (by decide +kernel)

private theorem order853 : 853 ≤ capacity ((853 - gainAt 853) ^ 2) :=
  order_of_certificate (m := 853) (gain := gainAt 853) (xs := marks baseBose859 737880 47 790 853) (by decide +kernel)

private theorem order854 : 854 ≤ capacity ((854 - gainAt 854) ^ 2) :=
  order_of_certificate (m := 854) (gain := gainAt 854) (xs := marks baseBose859 737880 47 789 854) (by decide +kernel)

private theorem order855 : 855 ≤ capacity ((855 - gainAt 855) ^ 2) :=
  order_of_certificate (m := 855) (gain := gainAt 855) (xs := marks baseBose859 737880 47 788 855) (by decide +kernel)

theorem range844 (m : ℕ) (hl : 844 ≤ m) (hh : m ≤ 855) :
    m ≤ capacity ((m - gainAt m) ^ 2) := by
  by_cases eq844 : m = 844
  · subst m; exact order844
  by_cases eq845 : m = 845
  · subst m; exact order845
  by_cases eq846 : m = 846
  · subst m; exact order846
  by_cases eq847 : m = 847
  · subst m; exact order847
  by_cases eq848 : m = 848
  · subst m; exact order848
  by_cases eq849 : m = 849
  · subst m; exact order849
  by_cases eq850 : m = 850
  · subst m; exact order850
  by_cases eq851 : m = 851
  · subst m; exact order851
  by_cases eq852 : m = 852
  · subst m; exact order852
  by_cases eq853 : m = 853
  · subst m; exact order853
  by_cases eq854 : m = 854
  · subst m; exact order854
  have eq : m = 855 := by omega
  subst m
  exact order855

end W866.RulerEnvelope
