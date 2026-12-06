import GainBases787

namespace W866.GainThree

open W866.SidonCrops
set_option maxRecDepth 200000
set_option maxHeartbeats 50000000

private theorem order796 : 796 ≤ capacity ((796-3)^2) :=
  capacity_of_certificate 796 (marks base797 635208 1 162 796) (by decide +kernel)

private theorem order797 : 797 ≤ capacity ((797-3)^2) :=
  capacity_of_certificate 797 (marks base797 635208 5 23 797) (by decide +kernel)

private theorem order798 : 798 ≤ capacity ((798-3)^2) :=
  capacity_of_certificate 798 (marks base809 654480 71 725 798) (by decide +kernel)

private theorem order799 : 799 ≤ capacity ((799-3)^2) :=
  capacity_of_certificate 799 (marks base809 654480 29 272 799) (by decide +kernel)

private theorem order800 : 800 ≤ capacity ((800-3)^2) :=
  capacity_of_certificate 800 (marks base809 654480 7 165 800) (by decide +kernel)

private theorem order801 : 801 ≤ capacity ((801-3)^2) :=
  capacity_of_certificate 801 (marks base809 654480 7 165 801) (by decide +kernel)

private theorem order802 : 802 ≤ capacity ((802-3)^2) :=
  capacity_of_certificate 802 (marks base809 654480 7 165 802) (by decide +kernel)

private theorem order803 : 803 ≤ capacity ((803-3)^2) :=
  capacity_of_certificate 803 (marks base809 654480 7 165 803) (by decide +kernel)

private theorem order804 : 804 ≤ capacity ((804-3)^2) :=
  capacity_of_certificate 804 (marks base811 657720 1 42 804) (by decide +kernel)

private theorem order805 : 805 ≤ capacity ((805-3)^2) :=
  capacity_of_certificate 805 (marks base809 654480 1 453 805) (by decide +kernel)

private theorem order806 : 806 ≤ capacity ((806-3)^2) :=
  capacity_of_certificate 806 (marks base809 654480 1 799 806) (by decide +kernel)

private theorem order807 : 807 ≤ capacity ((807-3)^2) :=
  capacity_of_certificate 807 (marks base809 654480 1 453 807) (by decide +kernel)

theorem range796 (m : ℕ) (hl : 796 ≤ m) (hh : m ≤ 807) :
    m ≤ capacity ((m-3)^2) := by
  by_cases e796 : m = 796
  · subst m; exact order796
  by_cases e797 : m = 797
  · subst m; exact order797
  by_cases e798 : m = 798
  · subst m; exact order798
  by_cases e799 : m = 799
  · subst m; exact order799
  by_cases e800 : m = 800
  · subst m; exact order800
  by_cases e801 : m = 801
  · subst m; exact order801
  by_cases e802 : m = 802
  · subst m; exact order802
  by_cases e803 : m = 803
  · subst m; exact order803
  by_cases e804 : m = 804
  · subst m; exact order804
  by_cases e805 : m = 805
  · subst m; exact order805
  by_cases e806 : m = 806
  · subst m; exact order806
  have e : m = 807 := by omega
  subst m
  exact order807

end W866.GainThree
