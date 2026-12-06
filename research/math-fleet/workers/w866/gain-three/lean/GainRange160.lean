import GainBases139

namespace W866.GainThree

open W866.SidonCrops
set_option maxRecDepth 200000
set_option maxHeartbeats 50000000

private theorem order160 : 160 ≤ capacity ((160-3)^2) :=
  capacity_of_certificate 160 (marks base163 26568 29 61 160) (by decide +kernel)

private theorem order161 : 161 ≤ capacity ((161-3)^2) :=
  capacity_of_certificate 161 (marks base163 26568 29 60 161) (by decide +kernel)

private theorem order162 : 162 ≤ capacity ((162-3)^2) :=
  capacity_of_certificate 162 (marks base163 26568 23 15 162) (by decide +kernel)

private theorem order163 : 163 ≤ capacity ((163-3)^2) :=
  capacity_of_certificate 163 (marks base167 27888 1 89 163) (by decide +kernel)

private theorem order164 : 164 ≤ capacity ((164-3)^2) :=
  capacity_of_certificate 164 (marks base167 27888 1 88 164) (by decide +kernel)

private theorem order165 : 165 ≤ capacity ((165-3)^2) :=
  capacity_of_certificate 165 (marks base167 27888 1 88 165) (by decide +kernel)

private theorem order166 : 166 ≤ capacity ((166-3)^2) :=
  capacity_of_certificate 166 (marks base167 27888 1 88 166) (by decide +kernel)

private theorem order167 : 167 ≤ capacity ((167-3)^2) :=
  capacity_of_certificate 167 (marks base173 29928 11 46 167) (by decide +kernel)

private theorem order168 : 168 ≤ capacity ((168-3)^2) :=
  capacity_of_certificate 168 (marks base173 29928 17 28 168) (by decide +kernel)

private theorem order169 : 169 ≤ capacity ((169-3)^2) :=
  capacity_of_certificate 169 (marks base173 29928 17 28 169) (by decide +kernel)

private theorem order170 : 170 ≤ capacity ((170-3)^2) :=
  capacity_of_certificate 170 (marks base173 29928 17 28 170) (by decide +kernel)

private theorem order171 : 171 ≤ capacity ((171-3)^2) :=
  capacity_of_certificate 171 (marks base173 29928 1 50 171) (by decide +kernel)

theorem range160 (m : ℕ) (hl : 160 ≤ m) (hh : m ≤ 171) :
    m ≤ capacity ((m-3)^2) := by
  by_cases e160 : m = 160
  · subst m; exact order160
  by_cases e161 : m = 161
  · subst m; exact order161
  by_cases e162 : m = 162
  · subst m; exact order162
  by_cases e163 : m = 163
  · subst m; exact order163
  by_cases e164 : m = 164
  · subst m; exact order164
  by_cases e165 : m = 165
  · subst m; exact order165
  by_cases e166 : m = 166
  · subst m; exact order166
  by_cases e167 : m = 167
  · subst m; exact order167
  by_cases e168 : m = 168
  · subst m; exact order168
  by_cases e169 : m = 169
  · subst m; exact order169
  by_cases e170 : m = 170
  · subst m; exact order170
  have e : m = 171 := by omega
  subst m
  exact order171

end W866.GainThree
