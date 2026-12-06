import GainBases839

namespace W866.GainThree

open W866.SidonCrops
set_option maxRecDepth 200000
set_option maxHeartbeats 50000000

private theorem order844 : 844 ≤ capacity ((844-3)^2) :=
  capacity_of_certificate 844 (marks base853 727608 5 160 844) (by decide +kernel)

private theorem order845 : 845 ≤ capacity ((845-3)^2) :=
  capacity_of_certificate 845 (marks base853 727608 5 160 845) (by decide +kernel)

private theorem order846 : 846 ≤ capacity ((846-3)^2) :=
  capacity_of_certificate 846 (marks base853 727608 5 160 846) (by decide +kernel)

private theorem order847 : 847 ≤ capacity ((847-3)^2) :=
  capacity_of_certificate 847 (marks base853 727608 5 159 847) (by decide +kernel)

private theorem order848 : 848 ≤ capacity ((848-3)^2) :=
  capacity_of_certificate 848 (marks base853 727608 5 158 848) (by decide +kernel)

private theorem order849 : 849 ≤ capacity ((849-3)^2) :=
  capacity_of_certificate 849 (marks base853 727608 1 29 849) (by decide +kernel)

private theorem order850 : 850 ≤ capacity ((850-3)^2) :=
  capacity_of_certificate 850 (marks base853 727608 1 538 850) (by decide +kernel)

private theorem order851 : 851 ≤ capacity ((851-3)^2) :=
  capacity_of_certificate 851 (marks base853 727608 1 762 851) (by decide +kernel)

private theorem order852 : 852 ≤ capacity ((852-3)^2) :=
  capacity_of_certificate 852 (marks base853 727608 1 762 852) (by decide +kernel)

private theorem order853 : 853 ≤ capacity ((853-3)^2) :=
  capacity_of_certificate 853 (marks base853 727608 1 762 853) (by decide +kernel)

private theorem order854 : 854 ≤ capacity ((854-3)^2) :=
  capacity_of_certificate 854 (marks base859 737880 1 23 854) (by decide +kernel)

private theorem order855 : 855 ≤ capacity ((855-3)^2) :=
  capacity_of_certificate 855 (marks base857 734448 1 179 855) (by decide +kernel)

theorem range844 (m : ℕ) (hl : 844 ≤ m) (hh : m ≤ 855) :
    m ≤ capacity ((m-3)^2) := by
  by_cases e844 : m = 844
  · subst m; exact order844
  by_cases e845 : m = 845
  · subst m; exact order845
  by_cases e846 : m = 846
  · subst m; exact order846
  by_cases e847 : m = 847
  · subst m; exact order847
  by_cases e848 : m = 848
  · subst m; exact order848
  by_cases e849 : m = 849
  · subst m; exact order849
  by_cases e850 : m = 850
  · subst m; exact order850
  by_cases e851 : m = 851
  · subst m; exact order851
  by_cases e852 : m = 852
  · subst m; exact order852
  by_cases e853 : m = 853
  · subst m; exact order853
  by_cases e854 : m = 854
  · subst m; exact order854
  have e : m = 855 := by omega
  subst m
  exact order855

end W866.GainThree
