import EnvelopeBases96

namespace W866.RulerEnvelope

open W866.SidonCrops

set_option maxRecDepth 200000
set_option maxHeartbeats 50000000

private theorem order712 : 712 ≤ capacity ((712 - gainAt 712) ^ 2) :=
  order_of_certificate (m := 712) (gain := gainAt 712) (xs := marks baseBose719 516960 409 420 712) (by decide +kernel)

private theorem order713 : 713 ≤ capacity ((713 - gainAt 713) ^ 2) :=
  order_of_certificate (m := 713) (gain := gainAt 713) (xs := marks baseBose719 516960 251 183 713) (by decide +kernel)

private theorem order714 : 714 ≤ capacity ((714 - gainAt 714) ^ 2) :=
  order_of_certificate (m := 714) (gain := gainAt 714) (xs := marks baseBose719 516960 283 206 714) (by decide +kernel)

private theorem order715 : 715 ≤ capacity ((715 - gainAt 715) ^ 2) :=
  order_of_certificate (m := 715) (gain := gainAt 715) (xs := marks baseBose719 516960 193 269 715) (by decide +kernel)

private theorem order716 : 716 ≤ capacity ((716 - gainAt 716) ^ 2) :=
  order_of_certificate (m := 716) (gain := gainAt 716) (xs := marks baseBose727 528528 61 705 716) (by decide +kernel)

private theorem order717 : 717 ≤ capacity ((717 - gainAt 717) ^ 2) :=
  order_of_certificate (m := 717) (gain := gainAt 717) (xs := marks baseBose727 528528 61 705 717) (by decide +kernel)

private theorem order718 : 718 ≤ capacity ((718 - gainAt 718) ^ 2) :=
  order_of_certificate (m := 718) (gain := gainAt 718) (xs := marks baseBose719 516960 143 299 718) (by decide +kernel)

private theorem order719 : 719 ≤ capacity ((719 - gainAt 719) ^ 2) :=
  order_of_certificate (m := 719) (gain := gainAt 719) (xs := marks baseBose719 516960 161 169 719) (by decide +kernel)

private theorem order720 : 720 ≤ capacity ((720 - gainAt 720) ^ 2) :=
  order_of_certificate (m := 720) (gain := gainAt 720) (xs := marks baseBose727 528528 439 358 720) (by decide +kernel)

private theorem order721 : 721 ≤ capacity ((721 - gainAt 721) ^ 2) :=
  order_of_certificate (m := 721) (gain := gainAt 721) (xs := marks baseBose727 528528 215 395 721) (by decide +kernel)

private theorem order722 : 722 ≤ capacity ((722 - gainAt 722) ^ 2) :=
  order_of_certificate (m := 722) (gain := gainAt 722) (xs := marks baseBose727 528528 1 4 722) (by decide +kernel)

private theorem order723 : 723 ≤ capacity ((723 - gainAt 723) ^ 2) :=
  order_of_certificate (m := 723) (gain := gainAt 723) (xs := marks baseBose727 528528 1 4 723) (by decide +kernel)

theorem range712 (m : ℕ) (hl : 712 ≤ m) (hh : m ≤ 723) :
    m ≤ capacity ((m - gainAt m) ^ 2) := by
  by_cases eq712 : m = 712
  · subst m; exact order712
  by_cases eq713 : m = 713
  · subst m; exact order713
  by_cases eq714 : m = 714
  · subst m; exact order714
  by_cases eq715 : m = 715
  · subst m; exact order715
  by_cases eq716 : m = 716
  · subst m; exact order716
  by_cases eq717 : m = 717
  · subst m; exact order717
  by_cases eq718 : m = 718
  · subst m; exact order718
  by_cases eq719 : m = 719
  · subst m; exact order719
  by_cases eq720 : m = 720
  · subst m; exact order720
  by_cases eq721 : m = 721
  · subst m; exact order721
  by_cases eq722 : m = 722
  · subst m; exact order722
  have eq : m = 723 := by omega
  subst m
  exact order723

end W866.RulerEnvelope
