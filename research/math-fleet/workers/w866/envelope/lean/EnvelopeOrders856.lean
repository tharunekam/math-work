import EnvelopeBases112
import EnvelopeBases120

namespace W866.RulerEnvelope

open W866.SidonCrops

set_option maxRecDepth 200000
set_option maxHeartbeats 50000000

private theorem order856 : 856 ≤ capacity ((856 - gainAt 856) ^ 2) :=
  order_of_certificate (m := 856) (gain := gainAt 856) (xs := marks baseBose863 744768 19 284 856) (by decide +kernel)

private theorem order857 : 857 ≤ capacity ((857 - gainAt 857) ^ 2) :=
  order_of_certificate (m := 857) (gain := gainAt 857) (xs := marks baseBose859 737880 47 789 857) (by decide +kernel)

private theorem order858 : 858 ≤ capacity ((858 - gainAt 858) ^ 2) :=
  order_of_certificate (m := 858) (gain := gainAt 858) (xs := marks baseBose859 737880 47 788 858) (by decide +kernel)

private theorem order859 : 859 ≤ capacity ((859 - gainAt 859) ^ 2) :=
  order_of_certificate (m := 859) (gain := gainAt 859) (xs := marks baseBose863 744768 49 575 859) (by decide +kernel)

private theorem order860 : 860 ≤ capacity ((860 - gainAt 860) ^ 2) :=
  order_of_certificate (m := 860) (gain := gainAt 860) (xs := marks baseBose863 744768 49 575 860) (by decide +kernel)

private theorem order861 : 861 ≤ capacity ((861 - gainAt 861) ^ 2) :=
  order_of_certificate (m := 861) (gain := gainAt 861) (xs := marks baseBose863 744768 107 693 861) (by decide +kernel)

private theorem order862 : 862 ≤ capacity ((862 - gainAt 862) ^ 2) :=
  order_of_certificate (m := 862) (gain := gainAt 862) (xs := marks baseBose863 744768 107 692 862) (by decide +kernel)

private theorem order863 : 863 ≤ capacity ((863 - gainAt 863) ^ 2) :=
  order_of_certificate (m := 863) (gain := gainAt 863) (xs := marks baseBose863 744768 107 691 863) (by decide +kernel)

private theorem order864 : 864 ≤ capacity ((864 - gainAt 864) ^ 2) :=
  order_of_certificate (m := 864) (gain := gainAt 864) (xs := marks baseBose883 779688 2773 729 864) (by decide +kernel)

private theorem order865 : 865 ≤ capacity ((865 - gainAt 865) ^ 2) :=
  order_of_certificate (m := 865) (gain := gainAt 865) (xs := marks baseBose877 769128 745 549 865) (by decide +kernel)

private theorem order866 : 866 ≤ capacity ((866 - gainAt 866) ^ 2) :=
  order_of_certificate (m := 866) (gain := gainAt 866) (xs := marks baseBose877 769128 467 548 866) (by decide +kernel)

private theorem order867 : 867 ≤ capacity ((867 - gainAt 867) ^ 2) :=
  order_of_certificate (m := 867) (gain := gainAt 867) (xs := marks baseBose877 769128 227 513 867) (by decide +kernel)

theorem range856 (m : ℕ) (hl : 856 ≤ m) (hh : m ≤ 867) :
    m ≤ capacity ((m - gainAt m) ^ 2) := by
  by_cases eq856 : m = 856
  · subst m; exact order856
  by_cases eq857 : m = 857
  · subst m; exact order857
  by_cases eq858 : m = 858
  · subst m; exact order858
  by_cases eq859 : m = 859
  · subst m; exact order859
  by_cases eq860 : m = 860
  · subst m; exact order860
  by_cases eq861 : m = 861
  · subst m; exact order861
  by_cases eq862 : m = 862
  · subst m; exact order862
  by_cases eq863 : m = 863
  · subst m; exact order863
  by_cases eq864 : m = 864
  · subst m; exact order864
  by_cases eq865 : m = 865
  · subst m; exact order865
  by_cases eq866 : m = 866
  · subst m; exact order866
  have eq : m = 867 := by omega
  subst m
  exact order867

end W866.RulerEnvelope
