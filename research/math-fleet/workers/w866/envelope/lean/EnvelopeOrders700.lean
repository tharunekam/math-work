import EnvelopeBases96

namespace W866.RulerEnvelope

open W866.SidonCrops

set_option maxRecDepth 200000
set_option maxHeartbeats 50000000

private theorem order700 : 700 ≤ capacity ((700 - gainAt 700) ^ 2) :=
  order_of_certificate (m := 700) (gain := gainAt 700) (xs := marks baseBose709 502680 47 275 700) (by decide +kernel)

private theorem order701 : 701 ≤ capacity ((701 - gainAt 701) ^ 2) :=
  order_of_certificate (m := 701) (gain := gainAt 701) (xs := marks baseBose709 502680 47 273 701) (by decide +kernel)

private theorem order702 : 702 ≤ capacity ((702 - gainAt 702) ^ 2) :=
  order_of_certificate (m := 702) (gain := gainAt 702) (xs := marks baseBose709 502680 47 273 702) (by decide +kernel)

private theorem order703 : 703 ≤ capacity ((703 - gainAt 703) ^ 2) :=
  order_of_certificate (m := 703) (gain := gainAt 703) (xs := marks baseBose709 502680 47 272 703) (by decide +kernel)

private theorem order704 : 704 ≤ capacity ((704 - gainAt 704) ^ 2) :=
  order_of_certificate (m := 704) (gain := gainAt 704) (xs := marks baseBose709 502680 47 273 704) (by decide +kernel)

private theorem order705 : 705 ≤ capacity ((705 - gainAt 705) ^ 2) :=
  order_of_certificate (m := 705) (gain := gainAt 705) (xs := marks baseBose709 502680 97 107 705) (by decide +kernel)

private theorem order706 : 706 ≤ capacity ((706 - gainAt 706) ^ 2) :=
  order_of_certificate (m := 706) (gain := gainAt 706) (xs := marks baseBose709 502680 97 107 706) (by decide +kernel)

private theorem order707 : 707 ≤ capacity ((707 - gainAt 707) ^ 2) :=
  order_of_certificate (m := 707) (gain := gainAt 707) (xs := marks baseBose709 502680 13 33 707) (by decide +kernel)

private theorem order708 : 708 ≤ capacity ((708 - gainAt 708) ^ 2) :=
  order_of_certificate (m := 708) (gain := gainAt 708) (xs := marks baseBose709 502680 13 32 708) (by decide +kernel)

private theorem order709 : 709 ≤ capacity ((709 - gainAt 709) ^ 2) :=
  order_of_certificate (m := 709) (gain := gainAt 709) (xs := marks baseBose709 502680 13 32 709) (by decide +kernel)

private theorem order710 : 710 ≤ capacity ((710 - gainAt 710) ^ 2) :=
  order_of_certificate (m := 710) (gain := gainAt 710) (xs := marks baseBose719 516960 409 423 710) (by decide +kernel)

private theorem order711 : 711 ≤ capacity ((711 - gainAt 711) ^ 2) :=
  order_of_certificate (m := 711) (gain := gainAt 711) (xs := marks baseBose719 516960 409 422 711) (by decide +kernel)

theorem range700 (m : ℕ) (hl : 700 ≤ m) (hh : m ≤ 711) :
    m ≤ capacity ((m - gainAt m) ^ 2) := by
  by_cases eq700 : m = 700
  · subst m; exact order700
  by_cases eq701 : m = 701
  · subst m; exact order701
  by_cases eq702 : m = 702
  · subst m; exact order702
  by_cases eq703 : m = 703
  · subst m; exact order703
  by_cases eq704 : m = 704
  · subst m; exact order704
  by_cases eq705 : m = 705
  · subst m; exact order705
  by_cases eq706 : m = 706
  · subst m; exact order706
  by_cases eq707 : m = 707
  · subst m; exact order707
  by_cases eq708 : m = 708
  · subst m; exact order708
  by_cases eq709 : m = 709
  · subst m; exact order709
  by_cases eq710 : m = 710
  · subst m; exact order710
  have eq : m = 711 := by omega
  subst m
  exact order711

end W866.RulerEnvelope
