import EnvelopeBases24
import EnvelopeBases32

namespace W866.RulerEnvelope

open W866.SidonCrops

set_option maxRecDepth 200000
set_option maxHeartbeats 50000000

private theorem order256 : 256 ≤ capacity ((256 - gainAt 256) ^ 2) :=
  order_of_certificate (m := 256) (gain := gainAt 256) (xs := marks baseBose257 66048 151 82 256) (by decide +kernel)

private theorem order257 : 257 ≤ capacity ((257 - gainAt 257) ^ 2) :=
  order_of_certificate (m := 257) (gain := gainAt 257) (xs := marks baseBose257 66048 319 1 257) (by decide +kernel)

private theorem order258 : 258 ≤ capacity ((258 - gainAt 258) ^ 2) :=
  order_of_certificate (m := 258) (gain := gainAt 258) (xs := marks baseBose263 69168 1253 44 258) (by decide +kernel)

private theorem order259 : 259 ≤ capacity ((259 - gainAt 259) ^ 2) :=
  order_of_certificate (m := 259) (gain := gainAt 259) (xs := marks baseBose263 69168 179 172 259) (by decide +kernel)

private theorem order260 : 260 ≤ capacity ((260 - gainAt 260) ^ 2) :=
  order_of_certificate (m := 260) (gain := gainAt 260) (xs := marks baseBose263 69168 179 171 260) (by decide +kernel)

private theorem order261 : 261 ≤ capacity ((261 - gainAt 261) ^ 2) :=
  order_of_certificate (m := 261) (gain := gainAt 261) (xs := marks baseBose263 69168 19 109 261) (by decide +kernel)

private theorem order262 : 262 ≤ capacity ((262 - gainAt 262) ^ 2) :=
  order_of_certificate (m := 262) (gain := gainAt 262) (xs := marks baseBose263 69168 19 108 262) (by decide +kernel)

private theorem order263 : 263 ≤ capacity ((263 - gainAt 263) ^ 2) :=
  order_of_certificate (m := 263) (gain := gainAt 263) (xs := marks baseBose263 69168 179 168 263) (by decide +kernel)

private theorem order264 : 264 ≤ capacity ((264 - gainAt 264) ^ 2) :=
  order_of_certificate (m := 264) (gain := gainAt 264) (xs := marks baseBose271 73440 719 48 264) (by decide +kernel)

private theorem order265 : 265 ≤ capacity ((265 - gainAt 265) ^ 2) :=
  order_of_certificate (m := 265) (gain := gainAt 265) (xs := marks baseBose269 72360 163 4 265) (by decide +kernel)

private theorem order266 : 266 ≤ capacity ((266 - gainAt 266) ^ 2) :=
  order_of_certificate (m := 266) (gain := gainAt 266) (xs := marks baseBose269 72360 163 3 266) (by decide +kernel)

private theorem order267 : 267 ≤ capacity ((267 - gainAt 267) ^ 2) :=
  order_of_certificate (m := 267) (gain := gainAt 267) (xs := marks baseBose269 72360 163 2 267) (by decide +kernel)

theorem range256 (m : ℕ) (hl : 256 ≤ m) (hh : m ≤ 267) :
    m ≤ capacity ((m - gainAt m) ^ 2) := by
  by_cases eq256 : m = 256
  · subst m; exact order256
  by_cases eq257 : m = 257
  · subst m; exact order257
  by_cases eq258 : m = 258
  · subst m; exact order258
  by_cases eq259 : m = 259
  · subst m; exact order259
  by_cases eq260 : m = 260
  · subst m; exact order260
  by_cases eq261 : m = 261
  · subst m; exact order261
  by_cases eq262 : m = 262
  · subst m; exact order262
  by_cases eq263 : m = 263
  · subst m; exact order263
  by_cases eq264 : m = 264
  · subst m; exact order264
  by_cases eq265 : m = 265
  · subst m; exact order265
  by_cases eq266 : m = 266
  · subst m; exact order266
  have eq : m = 267 := by omega
  subst m
  exact order267

end W866.RulerEnvelope
