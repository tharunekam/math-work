import GainBases839

namespace W866.GainThree

open W866.SidonCrops
set_option maxRecDepth 200000
set_option maxHeartbeats 50000000

private theorem order868 : 868 ≤ capacity ((868-3)^2) :=
  capacity_of_certificate 868 (marks base877 769128 7 266 868) (by decide +kernel)

private theorem order869 : 869 ≤ capacity ((869-3)^2) :=
  capacity_of_certificate 869 (marks base877 769128 1 548 869) (by decide +kernel)

private theorem order870 : 870 ≤ capacity ((870-3)^2) :=
  capacity_of_certificate 870 (marks base881 776160 1 159 870) (by decide +kernel)

private theorem order871 : 871 ≤ capacity ((871-3)^2) :=
  capacity_of_certificate 871 (marks base877 769128 1 546 871) (by decide +kernel)

private theorem order872 : 872 ≤ capacity ((872-3)^2) :=
  capacity_of_certificate 872 (marks base877 769128 1 545 872) (by decide +kernel)

private theorem order873 : 873 ≤ capacity ((873-3)^2) :=
  capacity_of_certificate 873 (marks base877 769128 1 544 873) (by decide +kernel)

private theorem order874 : 874 ≤ capacity ((874-3)^2) :=
  capacity_of_certificate 874 (marks base881 776160 1 149 874) (by decide +kernel)

private theorem order875 : 875 ≤ capacity ((875-3)^2) :=
  capacity_of_certificate 875 (marks base881 776160 1 149 875) (by decide +kernel)

private theorem order876 : 876 ≤ capacity ((876-3)^2) :=
  capacity_of_certificate 876 (marks base877 769128 1 541 876) (by decide +kernel)

private theorem order877 : 877 ≤ capacity ((877-3)^2) :=
  capacity_of_certificate 877 (marks base877 769128 1 544 877) (by decide +kernel)

private theorem order878 : 878 ≤ capacity ((878-3)^2) :=
  capacity_of_certificate 878 (marks base881 776160 1 159 878) (by decide +kernel)

private theorem order879 : 879 ≤ capacity ((879-3)^2) :=
  capacity_of_certificate 879 (marks base881 776160 1 161 879) (by decide +kernel)

theorem range868 (m : ℕ) (hl : 868 ≤ m) (hh : m ≤ 879) :
    m ≤ capacity ((m-3)^2) := by
  by_cases e868 : m = 868
  · subst m; exact order868
  by_cases e869 : m = 869
  · subst m; exact order869
  by_cases e870 : m = 870
  · subst m; exact order870
  by_cases e871 : m = 871
  · subst m; exact order871
  by_cases e872 : m = 872
  · subst m; exact order872
  by_cases e873 : m = 873
  · subst m; exact order873
  by_cases e874 : m = 874
  · subst m; exact order874
  by_cases e875 : m = 875
  · subst m; exact order875
  by_cases e876 : m = 876
  · subst m; exact order876
  by_cases e877 : m = 877
  · subst m; exact order877
  by_cases e878 : m = 878
  · subst m; exact order878
  have e : m = 879 := by omega
  subst m
  exact order879

end W866.GainThree
