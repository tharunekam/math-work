import BilateralWords

namespace Erdos142Interval90.Bilateral
open FourTermInterval Erdos142Interval90.FourteenPrefixes
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private def p05_00Tree : Tree := (.split 82 (.split 3 (.split 5 (.split 9 (.split 88 (.split 78 (.split 1 (.split 76 (.split 7 .thin .thin) .thin) (.split 76 .thin .thin)) (.split 1 .thin .thin)) (.split 78 .thin .thin)) (.split 88 (.split 76 .thin .thin) .thin)) (.split 1 (.split 60 (.split 7 .thin .thin) .thin) .thin)) (.split 9 (.split 60 (.split 86 .thin .thin) .thin) .thin)) (.split 3 (.split 5 (.split 9 .thin .thin) .thin) .thin))

private theorem p05_00 {s : Nat → Bool} (free : Free s 90)
    (hl : prefix s = 7461431) (hr : prefix (reflect s) = 6003255) : Result s winners := by
  have held := held_pair (seed := 815423011740227317197440277) hl hr (by decide) (by decide +kernel)
  exact sound p05_00Tree winners 815423011740227317197440277 0 (by decide +kernel) free held (by simp)

private def p05_01Tree : Tree := (.split 1 (.split 5 (.split 9 (.split 60 (.split 3 (.split 80 (.split 7 (.split 84 (.split 86 .thin .thin) .thin) (.split 86 .thin .thin)) (.split 7 .thin .thin)) (.split 80 (.split 86 .thin .thin) .thin)) (.split 3 (.split 7 .thin .thin) .thin)) (.split 3 (.split 60 (.split 86 .thin .thin) .thin) .thin)) (.split 60 (.split 7 (.split 78 .thin .thin) .thin) .thin)) (.split 5 (.split 78 (.split 9 (.split 76 .thin .thin) .thin) .thin) .thin))

private theorem p05_01 {s : Nat → Bool} (free : Free s 90)
    (hl : prefix s = 7461431) (hr : prefix (reflect s) = 6003259) : Result s winners := by
  have held := held_pair (seed := 786408792069476217004492053) hl hr (by decide) (by decide +kernel)
  exact sound p05_01Tree winners 786408792069476217004492053 0 (by decide +kernel) free held (by simp)

private def p05_02Tree : Tree := (.split 82 (.split 3 (.split 60 (.split 74 (.split 7 (.split 78 (.split 5 (.split 19 (.split 86 (.split 9 .thin .thin) .thin) (.split 9 .thin .thin)) (.split 19 (.split 86 .thin .thin) .thin)) (.split 19 (.split 86 .thin .thin) .thin)) (.split 5 (.split 78 (.split 86 .thin .thin) .thin) (.split 86 .thin .thin))) (.split 7 (.split 9 (.split 19 .thin .thin) .thin) .thin)) (.split 74 (.split 7 (.split 5 (.split 1 .thin .thin) .thin) .thin) .thin)) (.split 60 (.split 9 (.split 74 (.split 78 (.split 88 .thin .thin) .thin) (.split 88 .thin .thin)) (.split 74 .thin .thin)) (.split 9 .thin .thin))) (.split 5 (.split 74 (.split 78 (.split 3 (.split 86 .thin .thin) .thin) .thin) (.split 78 .thin .thin)) (.split 60 .thin .thin)))

private theorem p05_02 {s : Nat → Bool} (free : Free s 90)
    (hl : prefix s = 7461431) (hr : prefix (reflect s) = 7033703) : Result s winners := by
  have held := held_pair (seed := 813165574716423081554085141) hl hr (by decide) (by decide +kernel)
  exact sound p05_02Tree winners 813165574716423081554085141 0 (by decide +kernel) free held (by simp)

private def p05_03Tree : Tree := (.split 82 (.split 3 (.split 7 (.split 74 (.split 9 (.split 78 (.split 1 (.split 5 (.split 86 (.split 11 .thin (.split 13 .thin (.split 19 .thin (.split 27 .thin (.split 68 .thin (.split 72 .thin (.split 76 .thin .thin))))))) .thin) (.split 84 .thin .thin)) (.split 5 (.split 86 .thin .thin) .thin)) (.split 1 (.split 5 .thin .thin) .thin)) (.split 80 (.split 1 .thin .thin) .thin)) (.split 9 (.split 1 .thin .thin) .thin)) (.split 74 (.split 80 (.split 5 .thin .thin) .thin) .thin)) (.split 74 (.split 9 (.split 86 (.split 7 .thin .thin) .thin) .thin) .thin)) (.split 3 (.split 9 (.split 80 (.split 5 .thin .thin) .thin) .thin) .thin))

private theorem p05_03 {s : Nat → Bool} (free : Free s 90)
    (hl : prefix s = 7461431) (hr : prefix (reflect s) = 7220461) : Result s winners := by
  have held := held_pair (seed := 668121157137019203420947733) hl hr (by decide) (by decide +kernel)
  exact sound p05_03Tree winners 668121157137019203420947733 0 (by decide +kernel) free held (by simp)

private def p05_04Tree : Tree := (.split 1 (.split 7 (.split 3 (.split 11 (.split 80 (.split 86 (.split 19 (.split 50 (.split 82 (.split 29 .thin .thin) .thin) (.split 29 .thin .thin)) (.split 50 (.split 76 .thin .thin) .thin)) (.split 39 (.split 50 .thin .thin) .thin)) (.split 86 (.split 19 (.split 29 .thin .thin) .thin) .thin)) (.split 80 (.split 88 (.split 50 (.split 84 .thin .thin) .thin) .thin) (.split 19 .thin .thin))) (.split 80 (.split 88 (.split 11 (.split 39 (.split 50 .thin .thin) .thin) (.split 50 .thin .thin)) (.split 11 .thin .thin)) (.split 11 (.split 19 .thin .thin) .thin))) (.split 5 (.split 84 (.split 19 (.split 50 .thin .thin) .thin) .thin) (.split 19 .thin .thin))) (.split 5 (.split 76 (.split 78 (.split 9 .thin .thin) .thin) (.split 78 .thin .thin)) (.split 76 (.split 78 .thin .thin) .thin)))

private theorem p05_04 {s : Nat → Bool} (free : Free s 90)
    (hl : prefix s = 7461431) (hr : prefix (reflect s) = 7452855) : Result s winners := by
  have held := held_pair (seed := 815458438674081017047024917) hl hr (by decide) (by decide +kernel)
  exact sound p05_04Tree winners 815458438674081017047024917 0 (by decide +kernel) free held (by simp)

private def p05_05Tree : Tree := (.split 1 (.split 60 (.split 7 (.split 29 (.split 82 (.split 86 (.split 3 (.split 11 (.split 19 (.split 50 (.split 78 .thin .thin) .thin) (.split 78 .thin .thin)) (.split 19 (.split 50 .thin .thin) .thin)) (.split 19 (.split 50 .thin .thin) .thin)) (.split 39 (.split 3 .thin .thin) .thin)) (.split 3 (.split 5 (.split 50 .thin .thin) .thin) .thin)) (.split 82 (.split 86 (.split 3 (.split 78 .thin .thin) .thin) .thin) .thin)) (.split 86 (.split 3 (.split 19 (.split 78 .thin .thin) .thin) (.split 19 .thin .thin)) .thin)) (.split 7 (.split 3 (.split 11 (.split 86 .thin .thin) .thin) .thin) .thin)) (.split 60 (.split 86 (.split 11 (.split 78 (.split 82 .thin .thin) .thin) (.split 78 .thin .thin)) (.split 80 .thin .thin)) .thin))

private theorem p05_05 {s : Nat → Bool} (free : Free s 90)
    (hl : prefix s = 7461431) (hr : prefix (reflect s) = 7461431) : Result s winners := by
  have held := held_pair (seed := 815423014007930467066840341) hl hr (by decide) (by decide +kernel)
  exact sound p05_05Tree winners 815423014007930467066840341 0 (by decide +kernel) free held (by simp)

private def p05_06Tree : Tree := (.split 78 (.split 1 (.split 3 (.split 7 (.split 60 (.split 80 (.split 11 (.split 82 .thin .thin) .thin) .thin) (.split 5 .thin .thin)) (.split 60 (.split 80 .thin .thin) .thin)) (.split 60 (.split 82 (.split 9 .thin .thin) .thin) .thin)) (.split 60 (.split 80 (.split 11 .thin .thin) .thin) .thin)) (.split 1 (.split 3 (.split 7 .thin .thin) .thin) .thin))

private theorem p05_06 {s : Nat → Bool} (free : Free s 90)
    (hl : prefix s = 7461431) (hr : prefix (reflect s) = 7562603) : Result s winners := by
  have held := held_pair (seed := 784149556486435944819590421) hl hr (by decide) (by decide +kernel)
  exact sound p05_06Tree winners 784149556486435944819590421 0 (by decide +kernel) free held (by simp)

private def p05_07Tree : Tree := (.split 1 (.split 82 (.split 3 (.split 78 (.split 86 (.split 7 (.split 11 (.split 60 .thin .thin) .thin) .thin) .thin) (.split 86 .thin .thin)) (.split 9 (.split 60 .thin .thin) .thin)) (.split 3 (.split 11 .thin .thin) .thin)) (.split 78 (.split 5 .thin .thin) .thin))

private theorem p05_07 {s : Nat → Bool} (free : Free s 90)
    (hl : prefix s = 7461431) (hr : prefix (reflect s) = 7576119) : Result s winners := by
  have held := held_pair (seed := 815423011738116254872110357) hl hr (by decide) (by decide +kernel)
  exact sound p05_07Tree winners 815423011738116254872110357 0 (by decide +kernel) free held (by simp)

private def p05_08Tree : Tree := (.split 78 (.split 1 (.split 5 (.split 7 (.split 74 (.split 82 (.split 86 (.split 3 .thin .thin) .thin) .thin) (.split 82 .thin .thin)) (.split 74 (.split 82 .thin .thin) .thin)) (.split 7 (.split 82 (.split 74 .thin .thin) .thin) .thin)) (.split 11 (.split 74 (.split 86 .thin .thin) .thin) .thin)) (.split 1 (.split 11 (.split 84 .thin .thin) .thin) .thin))

private theorem p05_08 {s : Nat → Bool} (free : Free s 90)
    (hl : prefix s = 7461431) (hr : prefix (reflect s) = 7744743) : Result s winners := by
  have held := held_pair (seed := 813192255489085854525424917) hl hr (by decide) (by decide +kernel)
  exact sound p05_08Tree winners 813192255489085854525424917 0 (by decide +kernel) free held (by simp)

private def p05_09Tree : Tree := (.split 82 (.split 7 (.split 78 (.split 11 (.split 1 (.split 74 (.split 3 (.split 80 (.split 9 (.split 84 .thin .thin) (.split 84 .thin .thin)) (.split 9 .thin .thin)) (.split 86 (.split 9 .thin .thin) .thin)) (.split 3 (.split 9 .thin .thin) .thin)) (.split 74 (.split 80 (.split 84 .thin .thin) .thin) .thin)) (.split 1 (.split 86 (.split 3 .thin .thin) .thin) .thin)) (.split 11 (.split 1 (.split 84 .thin .thin) .thin) .thin)) (.split 80 (.split 11 (.split 3 (.split 84 .thin .thin) .thin) .thin) .thin)) (.split 9 (.split 80 (.split 3 (.split 7 .thin .thin) .thin) .thin) .thin))

private theorem p05_09 {s : Nat → Bool} (free : Free s 90)
    (hl : prefix s = 7461431) (hr : prefix (reflect s) = 7744749) : Result s winners := by
  have held := held_pair (seed := 668121157135330353560683797) hl hr (by decide) (by decide +kernel)
  exact sound p05_09Tree winners 668121157135330353560683797 0 (by decide +kernel) free held (by simp)

private def p05_10Tree : Tree := (.split 1 (.split 78 (.split 5 (.split 7 (.split 74 (.split 86 (.split 3 (.split 9 .thin .thin) (.split 9 .thin .thin)) (.split 3 .thin .thin)) (.split 86 .thin .thin)) (.split 72 (.split 86 .thin .thin) .thin)) (.split 7 (.split 72 (.split 86 .thin .thin) .thin) .thin)) (.split 5 (.split 86 (.split 7 .thin .thin) .thin) (.split 86 .thin .thin))) (.split 11 (.split 78 (.split 74 (.split 86 .thin .thin) .thin) .thin) (.split 78 .thin .thin)))

private theorem p05_10 {s : Nat → Bool} (free : Free s 90)
    (hl : prefix s = 7461431) (hr : prefix (reflect s) = 7744967) : Result s winners := by
  have held := held_pair (seed := 812597237312244279228499221) hl hr (by decide) (by decide +kernel)
  exact sound p05_10Tree winners 812597237312244279228499221 0 (by decide +kernel) free held (by simp)

private def p05_11Tree : Tree := (.split 1 (.split 5 (.split 78 (.split 7 (.split 86 (.split 3 (.split 9 .thin .thin) (.split 9 .thin .thin)) (.split 3 .thin .thin)) (.split 86 .thin .thin)) (.split 86 .thin .thin)) (.split 7 (.split 78 .thin .thin) .thin)) (.split 5 (.split 78 .thin .thin) .thin))

private theorem p05_11 {s : Nat → Bool} (free : Free s 90)
    (hl : prefix s = 7461431) (hr : prefix (reflect s) = 7769799) : Result s winners := by
  have held := held_pair (seed := 812590145115608690209326357) hl hr (by decide) (by decide +kernel)
  exact sound p05_11Tree winners 812590145115608690209326357 0 (by decide +kernel) free held (by simp)

theorem left5 {s : Nat → Bool} (free : Free s 90) (hl : prefix s = 7461431)
    (membership : prefix (reflect s) ∈ prefixes) : Result s winners := by
  simp only [prefixes, List.mem_cons, List.not_mem_nil, or_false] at membership
  rcases membership with h | h | h | h | h | h | h | h | h | h | h | h
  · exact p05_00 free hl h
  · exact p05_01 free hl h
  · exact p05_02 free hl h
  · exact p05_03 free hl h
  · exact p05_04 free hl h
  · exact p05_05 free hl h
  · exact p05_06 free hl h
  · exact p05_07 free hl h
  · exact p05_08 free hl h
  · exact p05_09 free hl h
  · exact p05_10 free hl h
  · exact p05_11 free hl h

end Erdos142Interval90.Bilateral
