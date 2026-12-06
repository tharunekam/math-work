import EnvelopeBases120

namespace W866.RulerEnvelope

open W866.SidonCrops

set_option maxRecDepth 200000
set_option maxHeartbeats 50000000

private theorem order868 : 868 ≤ capacity ((868 - gainAt 868) ^ 2) :=
  order_of_certificate (m := 868) (gain := gainAt 868) (xs := marks baseBose877 769128 227 512 868) (by decide +kernel)

private theorem order869 : 869 ≤ capacity ((869 - gainAt 869) ^ 2) :=
  order_of_certificate (m := 869) (gain := gainAt 869) (xs := marks baseBose877 769128 275 282 869) (by decide +kernel)

private theorem order870 : 870 ≤ capacity ((870 - gainAt 870) ^ 2) :=
  order_of_certificate (m := 870) (gain := gainAt 870) (xs := marks baseBose877 769128 43 660 870) (by decide +kernel)

private theorem order871 : 871 ≤ capacity ((871 - gainAt 871) ^ 2) :=
  order_of_certificate (m := 871) (gain := gainAt 871) (xs := marks baseBose877 769128 43 660 871) (by decide +kernel)

private theorem order872 : 872 ≤ capacity ((872 - gainAt 872) ^ 2) :=
  order_of_certificate (m := 872) (gain := gainAt 872) (xs := marks baseBose877 769128 43 660 872) (by decide +kernel)

private theorem order873 : 873 ≤ capacity ((873 - gainAt 873) ^ 2) :=
  order_of_certificate (m := 873) (gain := gainAt 873) (xs := marks baseBose877 769128 43 660 873) (by decide +kernel)

private theorem order874 : 874 ≤ capacity ((874 - gainAt 874) ^ 2) :=
  order_of_certificate (m := 874) (gain := gainAt 874) (xs := marks baseBose877 769128 43 660 874) (by decide +kernel)

private theorem order875 : 875 ≤ capacity ((875 - gainAt 875) ^ 2) :=
  order_of_certificate (m := 875) (gain := gainAt 875) (xs := marks baseBose877 769128 43 661 875) (by decide +kernel)

private theorem order876 : 876 ≤ capacity ((876 - gainAt 876) ^ 2) :=
  order_of_certificate (m := 876) (gain := gainAt 876) (xs := marks baseBose877 769128 43 660 876) (by decide +kernel)

private theorem order877 : 877 ≤ capacity ((877 - gainAt 877) ^ 2) :=
  order_of_certificate (m := 877) (gain := gainAt 877) (xs := marks baseBose881 776160 107 691 877) (by decide +kernel)

private theorem order878 : 878 ≤ capacity ((878 - gainAt 878) ^ 2) :=
  order_of_certificate (m := 878) (gain := gainAt 878) (xs := marks baseBose883 779688 1 4 878) (by decide +kernel)

private theorem order879 : 879 ≤ capacity ((879 - gainAt 879) ^ 2) :=
  order_of_certificate (m := 879) (gain := gainAt 879) (xs := marks baseBose883 779688 1 3 879) (by decide +kernel)

theorem range868 (m : ℕ) (hl : 868 ≤ m) (hh : m ≤ 879) :
    m ≤ capacity ((m - gainAt m) ^ 2) := by
  by_cases eq868 : m = 868
  · subst m; exact order868
  by_cases eq869 : m = 869
  · subst m; exact order869
  by_cases eq870 : m = 870
  · subst m; exact order870
  by_cases eq871 : m = 871
  · subst m; exact order871
  by_cases eq872 : m = 872
  · subst m; exact order872
  by_cases eq873 : m = 873
  · subst m; exact order873
  by_cases eq874 : m = 874
  · subst m; exact order874
  by_cases eq875 : m = 875
  · subst m; exact order875
  by_cases eq876 : m = 876
  · subst m; exact order876
  by_cases eq877 : m = 877
  · subst m; exact order877
  by_cases eq878 : m = 878
  · subst m; exact order878
  have eq : m = 879 := by omega
  subst m
  exact order879

end W866.RulerEnvelope
