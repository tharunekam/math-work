import GainBases229

namespace W866.GainThree

open W866.SidonCrops
set_option maxRecDepth 200000
set_option maxHeartbeats 50000000

private theorem order256 : 256 ≤ capacity ((256-3)^2) :=
  capacity_of_certificate 256 (marks base257 66048 5 242 256) (by decide +kernel)

private theorem order257 : 257 ≤ capacity ((257-3)^2) :=
  capacity_of_certificate 257 (marks base257 66048 1 189 257) (by decide +kernel)

private theorem order258 : 258 ≤ capacity ((258-3)^2) :=
  capacity_of_certificate 258 (marks base263 69168 17 257 258) (by decide +kernel)

private theorem order259 : 259 ≤ capacity ((259-3)^2) :=
  capacity_of_certificate 259 (marks base263 69168 5 198 259) (by decide +kernel)

private theorem order260 : 260 ≤ capacity ((260-3)^2) :=
  capacity_of_certificate 260 (marks base263 69168 5 197 260) (by decide +kernel)

private theorem order261 : 261 ≤ capacity ((261-3)^2) :=
  capacity_of_certificate 261 (marks base263 69168 5 195 261) (by decide +kernel)

private theorem order262 : 262 ≤ capacity ((262-3)^2) :=
  capacity_of_certificate 262 (marks base263 69168 5 195 262) (by decide +kernel)

private theorem order263 : 263 ≤ capacity ((263-3)^2) :=
  capacity_of_certificate 263 (marks base269 72360 1 196 263) (by decide +kernel)

private theorem order264 : 264 ≤ capacity ((264-3)^2) :=
  capacity_of_certificate 264 (marks base269 72360 1 195 264) (by decide +kernel)

private theorem order265 : 265 ≤ capacity ((265-3)^2) :=
  capacity_of_certificate 265 (marks base269 72360 1 194 265) (by decide +kernel)

private theorem order266 : 266 ≤ capacity ((266-3)^2) :=
  capacity_of_certificate 266 (marks base269 72360 1 194 266) (by decide +kernel)

private theorem order267 : 267 ≤ capacity ((267-3)^2) :=
  capacity_of_certificate 267 (marks base269 72360 1 193 267) (by decide +kernel)

theorem range256 (m : ℕ) (hl : 256 ≤ m) (hh : m ≤ 267) :
    m ≤ capacity ((m-3)^2) := by
  by_cases e256 : m = 256
  · subst m; exact order256
  by_cases e257 : m = 257
  · subst m; exact order257
  by_cases e258 : m = 258
  · subst m; exact order258
  by_cases e259 : m = 259
  · subst m; exact order259
  by_cases e260 : m = 260
  · subst m; exact order260
  by_cases e261 : m = 261
  · subst m; exact order261
  by_cases e262 : m = 262
  · subst m; exact order262
  by_cases e263 : m = 263
  · subst m; exact order263
  by_cases e264 : m = 264
  · subst m; exact order264
  by_cases e265 : m = 265
  · subst m; exact order265
  by_cases e266 : m = 266
  · subst m; exact order266
  have e : m = 267 := by omega
  subst m
  exact order267

end W866.GainThree
