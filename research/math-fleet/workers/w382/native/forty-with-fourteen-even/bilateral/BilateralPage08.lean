import BilateralWords

namespace Erdos142Interval90.Bilateral
open FourTermInterval Erdos142Interval90.FourteenPrefixes
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private def p08_00Tree : Tree := (.split 13 (.split 1 (.split 78 (.split 82 (.split 86 (.split 5 .thin .thin) .thin) .thin) (.split 76 .thin .thin)) (.split 78 (.split 9 .thin .thin) .thin)) (.split 84 .thin .thin))

private theorem p08_00 {s : Nat → Bool} (free : Free s 90)
    (hl : prefix s = 7744743) (hr : prefix (reflect s) = 6003255) : Result s winners := by
  have held := held_pair (seed := 815423011740227397510779925) hl hr (by decide) (by decide +kernel)
  exact sound p08_00Tree winners 815423011740227397510779925 0 (by decide +kernel) free held (by simp)

private def p08_01Tree : Tree := (.split 13 (.split 80 (.split 1 (.split 84 (.split 5 (.split 86 .thin .thin) .thin) .thin) (.split 84 .thin .thin)) (.split 1 .thin .thin)) (.split 3 .thin .thin))

private theorem p08_01 {s : Nat → Bool} (free : Free s 90)
    (hl : prefix s = 7744743) (hr : prefix (reflect s) = 6003259) : Result s winners := by
  have held := held_pair (seed := 786408792069476297317831701) hl hr (by decide) (by decide +kernel)
  exact sound p08_01Tree winners 786408792069476297317831701 0 (by decide +kernel) free held (by simp)

private def p08_02Tree : Tree := (.split 7 (.split 11 (.split 19 (.split 78 (.split 13 (.split 74 (.split 82 (.split 86 (.split 1 (.split 5 (.split 31 (.split 3 .thin (.split 9 .thin (.split 15 .thin .thin))) .thin) (.split 31 .thin .thin)) (.split 31 (.split 5 .thin .thin) .thin)) (.split 1 (.split 5 .thin .thin) .thin)) (.split 3 (.split 31 (.split 5 .thin .thin) .thin) (.split 31 .thin .thin))) (.split 82 (.split 1 (.split 5 (.split 31 .thin .thin) .thin) (.split 31 .thin .thin)) (.split 3 .thin .thin))) (.split 74 (.split 86 (.split 3 (.split 82 (.split 1 .thin (.split 5 .thin .thin)) .thin) (.split 82 .thin .thin)) (.split 3 .thin .thin)) (.split 3 (.split 64 .thin .thin) .thin))) (.split 31 (.split 3 (.split 84 (.split 88 .thin .thin) .thin) (.split 84 .thin .thin)) (.split 3 .thin .thin))) (.split 78 (.split 13 (.split 74 (.split 1 (.split 86 .thin .thin) .thin) .thin) (.split 74 .thin .thin)) .thin)) (.split 19 (.split 78 (.split 82 (.split 1 (.split 5 (.split 74 .thin .thin) .thin) (.split 74 .thin .thin)) (.split 3 .thin .thin)) (.split 3 .thin .thin)) (.split 78 (.split 1 .thin .thin) .thin))) (.split 78 (.split 5 (.split 11 (.split 74 (.split 19 (.split 76 .thin .thin) .thin) .thin) (.split 15 .thin .thin)) (.split 11 (.split 74 .thin .thin) .thin)) (.split 19 (.split 11 .thin .thin) .thin)))

private theorem p08_02 {s : Nat → Bool} (free : Free s 90)
    (hl : prefix s = 7744743) (hr : prefix (reflect s) = 7033703) : Result s winners := by
  have held := held_pair (seed := 813165574716423161867424789) hl hr (by decide) (by decide +kernel)
  exact sound p08_02Tree winners 813165574716423161867424789 0 (by decide +kernel) free held (by simp)

private def p08_03Tree : Tree := (.split 76 (.split 15 (.split 11 (.split 80 (.split 82 (.split 1 (.split 5 (.split 84 (.split 7 .thin .thin) .thin) (.split 84 .thin .thin)) (.split 84 (.split 5 .thin .thin) .thin)) (.split 1 (.split 5 .thin .thin) .thin)) (.split 82 (.split 1 (.split 5 .thin .thin) .thin) .thin)) (.split 80 (.split 82 (.split 1 (.split 84 .thin .thin) .thin) .thin) (.split 82 .thin .thin))) (.split 80 (.split 84 (.split 1 (.split 9 .thin .thin) .thin) .thin) (.split 1 .thin .thin))) (.split 5 (.split 11 (.split 15 (.split 86 .thin .thin) .thin) (.split 86 .thin .thin)) (.split 86 .thin .thin)))

private theorem p08_03 {s : Nat → Bool} (free : Free s 90)
    (hl : prefix s = 7744743) (hr : prefix (reflect s) = 7220461) : Result s winners := by
  have held := held_pair (seed := 668121157137019283734287381) hl hr (by decide) (by decide +kernel)
  exact sound p08_03Tree winners 668121157137019283734287381 0 (by decide +kernel) free held (by simp)

private def p08_04Tree : Tree := (.split 13 (.split 17 (.split 80 (.split 84 (.split 1 (.split 5 (.split 82 (.split 9 (.split 15 .thin .thin) (.split 15 .thin .thin)) (.split 9 .thin .thin)) (.split 82 (.split 9 .thin .thin) .thin)) (.split 15 (.split 82 (.split 9 .thin .thin) .thin) (.split 82 .thin .thin))) (.split 1 (.split 5 (.split 82 .thin .thin) .thin) (.split 82 .thin .thin))) (.split 1 (.split 5 (.split 84 .thin .thin) .thin) (.split 84 .thin .thin))) (.split 78 (.split 82 (.split 3 (.split 5 .thin .thin) .thin) .thin) (.split 3 .thin .thin))) (.split 84 (.split 3 (.split 80 (.split 86 .thin .thin) .thin) (.split 80 .thin .thin)) (.split 3 .thin .thin)))

private theorem p08_04 {s : Nat → Bool} (free : Free s 90)
    (hl : prefix s = 7744743) (hr : prefix (reflect s) = 7452855) : Result s winners := by
  have held := held_pair (seed := 815458438674081097360364565) hl hr (by decide) (by decide +kernel)
  exact sound p08_04Tree winners 815458438674081097360364565 0 (by decide +kernel) free held (by simp)

private def p08_05Tree : Tree := (.split 11 (.split 7 (.split 82 (.split 15 (.split 84 (.split 3 (.split 86 (.split 70 .thin .thin) .thin) (.split 86 .thin .thin)) (.split 3 .thin .thin)) (.split 86 (.split 1 .thin .thin) .thin)) (.split 84 (.split 3 .thin .thin) .thin)) (.split 78 (.split 5 (.split 76 .thin .thin) .thin) .thin)) (.split 88 (.split 1 (.split 5 .thin .thin) .thin) .thin))

private theorem p08_05 {s : Nat → Bool} (free : Free s 90)
    (hl : prefix s = 7744743) (hr : prefix (reflect s) = 7461431) : Result s winners := by
  have held := held_pair (seed := 815423014007930547380179989) hl hr (by decide) (by decide +kernel)
  exact sound p08_05Tree winners 815423014007930547380179989 0 (by decide +kernel) free held (by simp)

private def p08_06Tree : Tree := (.split 11 (.split 7 (.split 78 (.split 74 (.split 86 (.split 3 (.split 13 (.split 5 .thin .thin) .thin) (.split 13 .thin .thin)) (.split 3 .thin .thin)) (.split 3 (.split 13 .thin .thin) .thin)) (.split 3 (.split 17 .thin .thin) .thin)) (.split 78 (.split 5 (.split 74 .thin .thin) .thin) .thin)) (.split 78 (.split 1 (.split 5 .thin .thin) .thin) .thin))

private theorem p08_06 {s : Nat → Bool} (free : Free s 90)
    (hl : prefix s = 7744743) (hr : prefix (reflect s) = 7562603) : Result s winners := by
  have held := held_pair (seed := 784149556486436025132930069) hl hr (by decide) (by decide +kernel)
  exact sound p08_06Tree winners 784149556486436025132930069 0 (by decide +kernel) free held (by simp)

private def p08_07Tree : Tree := (.split 13 (.split 11 (.split 78 (.split 82 (.split 86 (.split 1 (.split 5 .thin .thin) .thin) .thin) (.split 1 .thin .thin)) (.split 1 (.split 76 .thin .thin) .thin)) (.split 86 (.split 1 (.split 5 .thin .thin) .thin) .thin)) (.split 84 (.split 3 .thin .thin) .thin))

private theorem p08_07 {s : Nat → Bool} (free : Free s 90)
    (hl : prefix s = 7744743) (hr : prefix (reflect s) = 7576119) : Result s winners := by
  have held := held_pair (seed := 815423011738116335185450005) hl hr (by decide) (by decide +kernel)
  exact sound p08_07Tree winners 815423011738116335185450005 0 (by decide +kernel) free held (by simp)

private def p08_08Tree : Tree := (.split 13 (.split 17 (.split 72 (.split 76 (.split 1 (.split 5 (.split 84 (.split 88 (.split 9 .thin .thin) .thin) (.split 9 .thin .thin)) (.split 84 (.split 88 .thin .thin) .thin)) (.split 84 (.split 88 (.split 5 .thin .thin) .thin) (.split 5 .thin .thin))) (.split 1 (.split 5 (.split 86 .thin .thin) .thin) (.split 86 .thin .thin))) (.split 74 (.split 86 (.split 1 .thin .thin) .thin) (.split 1 .thin .thin))) (.split 72 (.split 3 (.split 76 (.split 5 .thin .thin) .thin) (.split 76 .thin .thin)) .thin)) (.split 3 (.split 86 (.split 72 (.split 74 (.split 78 .thin .thin) .thin) (.split 74 .thin .thin)) (.split 72 .thin .thin)) (.split 86 (.split 74 .thin .thin) .thin)))

private theorem p08_08 {s : Nat → Bool} (free : Free s 90)
    (hl : prefix s = 7744743) (hr : prefix (reflect s) = 7744743) : Result s winners := by
  have held := held_pair (seed := 813192255489085934838764565) hl hr (by decide) (by decide +kernel)
  exact sound p08_08Tree winners 813192255489085934838764565 0 (by decide +kernel) free held (by simp)

private def p08_09Tree : Tree := (.split 13 (.split 17 (.split 72 (.split 74 (.split 82 (.split 1 (.split 5 (.split 78 (.split 86 .thin .thin) .thin) (.split 78 .thin .thin)) (.split 78 (.split 86 .thin .thin) .thin)) (.split 1 (.split 5 .thin .thin) .thin)) (.split 1 (.split 5 (.split 9 .thin .thin) .thin) (.split 5 .thin .thin))) (.split 74 (.split 86 (.split 1 .thin .thin) .thin) .thin)) (.split 72 (.split 82 (.split 3 (.split 78 .thin .thin) .thin) .thin) .thin)) (.split 3 (.split 74 (.split 82 (.split 86 (.split 78 .thin .thin) .thin) .thin) (.split 72 .thin .thin)) (.split 74 (.split 86 .thin .thin) .thin)))

private theorem p08_09 {s : Nat → Bool} (free : Free s 90)
    (hl : prefix s = 7744743) (hr : prefix (reflect s) = 7744749) : Result s winners := by
  have held := held_pair (seed := 668121157135330433874023445) hl hr (by decide) (by decide +kernel)
  exact sound p08_09Tree winners 668121157135330433874023445 0 (by decide +kernel) free held (by simp)

private def p08_10Tree : Tree := (.split 72 (.split 13 (.split 17 (.split 1 (.split 5 (.split 76 (.split 86 (.split 9 (.split 3 .thin (.split 7 .thin (.split 11 .thin .thin))) (.split 3 .thin (.split 7 .thin (.split 15 .thin (.split 74 .thin (.split 78 .thin (.split 80 .thin (.split 82 .thin .thin)))))))) (.split 9 .thin .thin)) (.split 86 (.split 9 .thin .thin) .thin)) (.split 76 (.split 86 (.split 9 .thin .thin) .thin) (.split 86 .thin .thin))) (.split 76 (.split 86 (.split 5 (.split 9 .thin .thin) (.split 9 .thin .thin)) (.split 5 .thin .thin)) (.split 86 (.split 5 .thin .thin) .thin))) (.split 3 (.split 5 (.split 76 .thin .thin) (.split 76 .thin .thin)) (.split 76 .thin .thin))) (.split 86 (.split 3 (.split 17 (.split 1 .thin (.split 5 .thin .thin)) (.split 5 .thin .thin)) (.split 17 .thin .thin)) (.split 3 .thin .thin))) (.split 7 (.split 11 (.split 86 (.split 13 .thin .thin) .thin) .thin) (.split 86 .thin .thin)))

private theorem p08_10 {s : Nat → Bool} (free : Free s 90)
    (hl : prefix s = 7744743) (hr : prefix (reflect s) = 7744967) : Result s winners := by
  have held := held_pair (seed := 812597237312244359541838869) hl hr (by decide) (by decide +kernel)
  exact sound p08_10Tree winners 812597237312244359541838869 0 (by decide +kernel) free held (by simp)

private def p08_11Tree : Tree := (.split 13 (.split 72 (.split 1 (.split 5 (.split 9 (.split 17 (.split 86 (.split 76 .thin .thin) .thin) (.split 86 .thin .thin)) (.split 7 (.split 76 .thin .thin) (.split 76 .thin .thin))) (.split 9 (.split 17 (.split 86 .thin .thin) .thin) (.split 7 .thin .thin))) (.split 9 (.split 86 (.split 5 (.split 11 .thin .thin) (.split 11 .thin .thin)) (.split 5 .thin .thin)) (.split 5 (.split 76 .thin .thin) (.split 76 .thin .thin)))) (.split 7 (.split 9 (.split 86 .thin .thin) .thin) (.split 9 .thin .thin))) (.split 3 (.split 84 (.split 72 .thin .thin) .thin) .thin))

private theorem p08_11 {s : Nat → Bool} (free : Free s 90)
    (hl : prefix s = 7744743) (hr : prefix (reflect s) = 7769799) : Result s winners := by
  have held := held_pair (seed := 812590145115608770522666005) hl hr (by decide) (by decide +kernel)
  exact sound p08_11Tree winners 812590145115608770522666005 0 (by decide +kernel) free held (by simp)

theorem left8 {s : Nat → Bool} (free : Free s 90) (hl : prefix s = 7744743)
    (membership : prefix (reflect s) ∈ prefixes) : Result s winners := by
  simp only [prefixes, List.mem_cons, List.not_mem_nil, or_false] at membership
  rcases membership with h | h | h | h | h | h | h | h | h | h | h | h
  · exact p08_00 free hl h
  · exact p08_01 free hl h
  · exact p08_02 free hl h
  · exact p08_03 free hl h
  · exact p08_04 free hl h
  · exact p08_05 free hl h
  · exact p08_06 free hl h
  · exact p08_07 free hl h
  · exact p08_08 free hl h
  · exact p08_09 free hl h
  · exact p08_10 free hl h
  · exact p08_11 free hl h

end Erdos142Interval90.Bilateral
