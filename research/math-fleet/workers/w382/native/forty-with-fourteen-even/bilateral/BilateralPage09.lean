import BilateralWords

namespace Erdos142Interval90.Bilateral
open FourTermInterval Erdos142Interval90.FourteenPrefixes
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private def p09_00Tree : Tree := (.split 13 (.split 9 (.split 80 (.split 5 (.split 76 (.split 88 (.split 78 .thin .thin) .thin) .thin) (.split 76 .thin .thin)) (.split 5 .thin .thin)) (.split 82 (.split 1 .thin .thin) .thin)) (.split 84 (.split 3 .thin .thin) .thin))

private theorem p09_00 {s : Nat → Bool} (free : Free s 90)
    (hl : prefix s = 7744749) (hr : prefix (reflect s) = 6003255) : Result s winners := by
  have held := held_pair (seed := 815423011740227397510779985) hl hr (by decide) (by decide +kernel)
  exact sound p09_00Tree winners 815423011740227397510779985 0 (by decide +kernel) free held (by simp)

private def p09_01Tree : Tree := (.split 13 (.split 80 (.split 9 (.split 5 (.split 1 (.split 62 (.split 78 .thin .thin) .thin) (.split 62 .thin .thin)) (.split 62 .thin .thin)) (.split 1 .thin .thin)) (.split 5 .thin .thin)) (.split 80 (.split 3 .thin .thin) .thin))

private theorem p09_01 {s : Nat → Bool} (free : Free s 90)
    (hl : prefix s = 7744749) (hr : prefix (reflect s) = 6003259) : Result s winners := by
  have held := held_pair (seed := 786408792069476297317831761) hl hr (by decide) (by decide +kernel)
  exact sound p09_01Tree winners 786408792069476297317831761 0 (by decide +kernel) free held (by simp)

private def p09_02Tree : Tree := (.split 7 (.split 9 (.split 78 (.split 11 (.split 82 (.split 5 (.split 13 (.split 74 (.split 86 (.split 1 (.split 19 .thin .thin) (.split 19 .thin .thin)) .thin) (.split 86 .thin .thin)) (.split 74 (.split 86 .thin .thin) .thin)) (.split 74 (.split 86 (.split 13 .thin .thin) .thin) .thin)) (.split 74 (.split 5 (.split 13 .thin .thin) .thin) .thin)) (.split 82 (.split 5 (.split 74 (.split 1 .thin .thin) .thin) .thin) .thin)) (.split 11 (.split 19 (.split 84 (.split 88 .thin .thin) .thin) .thin) (.split 19 .thin .thin))) (.split 76 (.split 64 (.split 74 (.split 78 (.split 86 .thin .thin) .thin) .thin) (.split 74 .thin .thin)) (.split 74 .thin .thin))) (.split 9 (.split 78 (.split 74 (.split 11 (.split 82 .thin .thin) .thin) .thin) .thin) (.split 74 .thin .thin)))

private theorem p09_02 {s : Nat → Bool} (free : Free s 90)
    (hl : prefix s = 7744749) (hr : prefix (reflect s) = 7033703) : Result s winners := by
  have held := held_pair (seed := 813165574716423161867424849) hl hr (by decide) (by decide +kernel)
  exact sound p09_02Tree winners 813165574716423161867424849 0 (by decide +kernel) free held (by simp)

private def p09_03Tree : Tree := (.split 62 (.split 5 (.split 76 (.split 9 (.split 13 (.split 72 (.split 80 (.split 84 (.split 1 (.split 15 (.split 82 .thin .thin) (.split 82 .thin .thin)) (.split 15 (.split 82 .thin .thin) (.split 82 .thin .thin))) (.split 1 .thin .thin)) (.split 82 (.split 1 .thin .thin) .thin)) (.split 74 (.split 86 (.split 1 .thin .thin) .thin) (.split 1 .thin .thin))) (.split 80 (.split 82 (.split 84 (.split 72 .thin .thin) .thin) .thin) (.split 82 .thin .thin))) (.split 80 (.split 82 (.split 7 (.split 84 .thin .thin) .thin) .thin) (.split 82 .thin .thin))) (.split 9 (.split 15 (.split 86 (.split 3 .thin (.split 7 .thin (.split 11 .thin (.split 19 .thin (.split 29 .thin (.split 72 .thin (.split 80 .thin .thin))))))) .thin) (.split 86 .thin .thin)) .thin)) (.split 76 (.split 80 (.split 82 (.split 11 (.split 84 .thin .thin) .thin) .thin) (.split 82 .thin .thin)) .thin)) (.split 5 (.split 9 (.split 13 (.split 84 (.split 1 .thin .thin) .thin) .thin) .thin) (.split 11 .thin .thin)))

private theorem p09_03 {s : Nat → Bool} (free : Free s 90)
    (hl : prefix s = 7744749) (hr : prefix (reflect s) = 7220461) : Result s winners := by
  have held := held_pair (seed := 668121157137019283734287441) hl hr (by decide) (by decide +kernel)
  exact sound p09_03Tree winners 668121157137019283734287441 0 (by decide +kernel) free held (by simp)

private def p09_04Tree : Tree := (.split 13 (.split 9 (.split 17 (.split 80 (.split 5 (.split 78 (.split 82 (.split 86 (.split 1 .thin .thin) .thin) (.split 1 .thin .thin)) (.split 82 (.split 1 .thin .thin) .thin)) (.split 82 (.split 84 .thin .thin) .thin)) (.split 5 (.split 86 .thin .thin) .thin)) (.split 78 (.split 82 (.split 5 .thin .thin) .thin) .thin)) (.split 7 (.split 80 (.split 17 (.split 82 .thin .thin) .thin) .thin) (.split 80 .thin .thin))) (.split 84 (.split 3 (.split 80 (.split 86 .thin .thin) .thin) (.split 80 .thin .thin)) (.split 3 .thin .thin)))

private theorem p09_04 {s : Nat → Bool} (free : Free s 90)
    (hl : prefix s = 7744749) (hr : prefix (reflect s) = 7452855) : Result s winners := by
  have held := held_pair (seed := 815458438674081097360364625) hl hr (by decide) (by decide +kernel)
  exact sound p09_04Tree winners 815458438674081097360364625 0 (by decide +kernel) free held (by simp)

private def p09_05Tree : Tree := (.split 7 (.split 11 (.split 82 (.split 15 (.split 78 (.split 86 (.split 3 (.split 62 (.split 9 (.split 70 .thin .thin) (.split 70 .thin .thin)) (.split 9 .thin .thin)) (.split 62 (.split 70 .thin .thin) .thin)) (.split 3 (.split 62 .thin .thin) .thin)) (.split 88 (.split 3 (.split 76 .thin .thin) .thin) .thin)) (.split 86 (.split 62 (.split 70 .thin .thin) .thin) .thin)) (.split 9 (.split 78 (.split 5 .thin .thin) .thin) .thin)) (.split 78 (.split 82 (.split 5 (.split 88 .thin .thin) .thin) .thin) (.split 82 .thin .thin))) (.split 9 (.split 80 (.split 86 (.split 78 .thin .thin) .thin) .thin) .thin))

private theorem p09_05 {s : Nat → Bool} (free : Free s 90)
    (hl : prefix s = 7744749) (hr : prefix (reflect s) = 7461431) : Result s winners := by
  have held := held_pair (seed := 815423014007930547380180049) hl hr (by decide) (by decide +kernel)
  exact sound p09_05Tree winners 815423014007930547380180049 0 (by decide +kernel) free held (by simp)

private def p09_06Tree : Tree := (.split 7 (.split 11 (.split 15 (.split 62 (.split 74 (.split 76 (.split 86 (.split 3 (.split 78 .thin .thin) .thin) .thin) (.split 86 .thin .thin)) (.split 76 (.split 3 .thin .thin) .thin)) (.split 3 (.split 17 .thin .thin) .thin)) (.split 62 (.split 74 (.split 86 .thin .thin) .thin) .thin)) (.split 62 (.split 78 (.split 5 .thin .thin) .thin) .thin)) (.split 80 (.split 9 (.split 76 (.split 11 .thin .thin) .thin) .thin) .thin))

private theorem p09_06 {s : Nat → Bool} (free : Free s 90)
    (hl : prefix s = 7744749) (hr : prefix (reflect s) = 7562603) : Result s winners := by
  have held := held_pair (seed := 784149556486436025132930129) hl hr (by decide) (by decide +kernel)
  exact sound p09_06Tree winners 784149556486436025132930129 0 (by decide +kernel) free held (by simp)

private def p09_07Tree : Tree := (.split 7 (.split 82 (.split 9 (.split 78 (.split 11 (.split 86 (.split 5 (.split 13 (.split 62 .thin .thin) .thin) (.split 62 .thin .thin)) (.split 5 .thin .thin)) (.split 86 (.split 5 .thin .thin) .thin)) (.split 11 (.split 76 .thin .thin) .thin)) (.split 62 (.split 76 (.split 78 .thin .thin) .thin) (.split 76 .thin .thin))) (.split 9 (.split 78 (.split 5 .thin .thin) .thin) .thin)) (.split 9 (.split 80 (.split 82 (.split 86 .thin .thin) .thin) .thin) .thin))

private theorem p09_07 {s : Nat → Bool} (free : Free s 90)
    (hl : prefix s = 7744749) (hr : prefix (reflect s) = 7576119) : Result s winners := by
  have held := held_pair (seed := 815423011738116335185450065) hl hr (by decide) (by decide +kernel)
  exact sound p09_07Tree winners 815423011738116335185450065 0 (by decide +kernel) free held (by simp)

private def p09_08Tree : Tree := (.split 7 (.split 15 (.split 76 (.split 3 (.split 11 (.split 86 (.split 72 (.split 74 (.split 78 .thin .thin) .thin) (.split 74 .thin .thin)) (.split 72 .thin .thin)) (.split 72 (.split 84 .thin .thin) .thin)) (.split 17 (.split 84 (.split 88 .thin .thin) .thin) .thin)) (.split 3 (.split 86 (.split 11 .thin .thin) .thin) .thin)) (.split 17 (.split 76 (.split 84 (.split 88 .thin .thin) .thin) .thin) (.split 76 .thin .thin))) (.split 72 (.split 9 (.split 76 (.split 84 (.split 88 .thin .thin) .thin) .thin) (.split 76 .thin .thin)) (.split 74 .thin .thin)))

private theorem p09_08 {s : Nat → Bool} (free : Free s 90)
    (hl : prefix s = 7744749) (hr : prefix (reflect s) = 7744743) : Result s winners := by
  have held := held_pair (seed := 813192255489085934838764625) hl hr (by decide) (by decide +kernel)
  exact sound p09_08Tree winners 813192255489085934838764625 0 (by decide +kernel) free held (by simp)

private def p09_09Tree : Tree := (.split 7 (.split 15 (.split 74 (.split 82 (.split 3 (.split 11 (.split 78 (.split 86 (.split 13 .thin .thin) .thin) .thin) (.split 78 .thin .thin)) (.split 86 (.split 11 .thin .thin) .thin)) (.split 11 (.split 3 .thin .thin) .thin)) (.split 3 (.split 11 (.split 72 .thin .thin) .thin) .thin)) (.split 74 (.split 82 (.split 86 (.split 78 .thin .thin) .thin) .thin) .thin)) (.split 72 (.split 9 (.split 74 (.split 82 (.split 78 .thin .thin) .thin) .thin) (.split 74 .thin .thin)) (.split 74 .thin .thin)))

private theorem p09_09 {s : Nat → Bool} (free : Free s 90)
    (hl : prefix s = 7744749) (hr : prefix (reflect s) = 7744749) : Result s winners := by
  have held := held_pair (seed := 668121157135330433874023505) hl hr (by decide) (by decide +kernel)
  exact sound p09_09Tree winners 668121157135330433874023505 0 (by decide +kernel) free held (by simp)

private def p09_10Tree : Tree := (.split 72 (.split 7 (.split 9 (.split 13 (.split 17 (.split 5 (.split 76 (.split 86 (.split 1 .thin (.split 3 .thin (.split 11 .thin (.split 15 .thin (.split 74 .thin (.split 78 .thin (.split 80 .thin (.split 82 .thin .thin)))))))) .thin) (.split 86 .thin .thin)) (.split 76 (.split 86 .thin .thin) .thin)) (.split 5 (.split 76 .thin .thin) .thin)) (.split 86 (.split 3 (.split 17 .thin .thin) (.split 17 .thin .thin)) .thin)) (.split 76 (.split 86 (.split 17 (.split 1 .thin (.split 5 .thin .thin)) (.split 5 .thin .thin)) .thin) (.split 86 .thin .thin))) (.split 9 (.split 76 (.split 86 (.split 3 .thin (.split 11 .thin .thin)) .thin) (.split 86 .thin .thin)) (.split 76 .thin .thin))) (.split 7 (.split 11 (.split 86 (.split 13 .thin .thin) .thin) .thin) .thin))

private theorem p09_10 {s : Nat → Bool} (free : Free s 90)
    (hl : prefix s = 7744749) (hr : prefix (reflect s) = 7744967) : Result s winners := by
  have held := held_pair (seed := 812597237312244359541838929) hl hr (by decide) (by decide +kernel)
  exact sound p09_10Tree winners 812597237312244359541838929 0 (by decide +kernel) free held (by simp)

private def p09_11Tree : Tree := (.split 7 (.split 9 (.split 13 (.split 72 (.split 5 (.split 78 (.split 86 (.split 11 (.split 1 .thin (.split 3 .thin (.split 15 .thin (.split 17 .thin (.split 21 .thin (.split 76 .thin (.split 80 .thin (.split 84 .thin .thin)))))))) (.split 1 .thin (.split 3 .thin (.split 15 .thin (.split 21 .thin (.split 76 .thin (.split 80 .thin (.split 84 .thin .thin)))))))) (.split 11 .thin .thin)) (.split 86 (.split 11 .thin .thin) .thin)) (.split 78 (.split 86 (.split 11 .thin .thin) .thin) (.split 86 .thin .thin))) (.split 86 (.split 11 .thin .thin) .thin)) (.split 3 (.split 78 (.split 86 .thin .thin) .thin) (.split 86 .thin .thin))) (.split 78 (.split 13 (.split 72 (.split 86 .thin .thin) (.split 86 .thin .thin)) (.split 5 .thin .thin)) (.split 13 .thin .thin))) (.split 9 (.split 72 (.split 86 (.split 76 .thin .thin) .thin) .thin) .thin))

private theorem p09_11 {s : Nat → Bool} (free : Free s 90)
    (hl : prefix s = 7744749) (hr : prefix (reflect s) = 7769799) : Result s winners := by
  have held := held_pair (seed := 812590145115608770522666065) hl hr (by decide) (by decide +kernel)
  exact sound p09_11Tree winners 812590145115608770522666065 0 (by decide +kernel) free held (by simp)

theorem left9 {s : Nat → Bool} (free : Free s 90) (hl : prefix s = 7744749)
    (membership : prefix (reflect s) ∈ prefixes) : Result s winners := by
  simp only [prefixes, List.mem_cons, List.not_mem_nil, or_false] at membership
  rcases membership with h | h | h | h | h | h | h | h | h | h | h | h
  · exact p09_00 free hl h
  · exact p09_01 free hl h
  · exact p09_02 free hl h
  · exact p09_03 free hl h
  · exact p09_04 free hl h
  · exact p09_05 free hl h
  · exact p09_06 free hl h
  · exact p09_07 free hl h
  · exact p09_08 free hl h
  · exact p09_09 free hl h
  · exact p09_10 free hl h
  · exact p09_11 free hl h

end Erdos142Interval90.Bilateral
