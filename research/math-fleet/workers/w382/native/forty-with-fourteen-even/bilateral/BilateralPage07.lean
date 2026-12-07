import BilateralWords

namespace Erdos142Interval90.Bilateral
open FourTermInterval Erdos142Interval90.FourteenPrefixes
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private def p07_00Tree : Tree := (.split 5 (.split 9 (.split 82 (.split 86 (.split 1 (.split 13 (.split 78 .thin .thin) .thin) .thin) .thin) .thin) (.split 82 .thin .thin)) (.split 7 (.split 60 .thin .thin) .thin))

private theorem p07_00 {s : Nat → Bool} (free : Free s 90)
    (hl : prefix s = 7576119) (hr : prefix (reflect s) = 6003255) : Result s winners := by
  have held := held_pair (seed := 815423011740227334108874005) hl hr (by decide) (by decide +kernel)
  exact sound p07_00Tree winners 815423011740227334108874005 0 (by decide +kernel) free held (by simp)

private def p07_01Tree : Tree := (.split 5 (.split 9 (.split 60 (.split 80 (.split 1 (.split 13 (.split 84 .thin .thin) .thin) .thin) .thin) (.split 3 .thin .thin)) (.split 86 .thin .thin)) (.split 7 (.split 60 .thin .thin) .thin))

private theorem p07_01 {s : Nat → Bool} (free : Free s 90)
    (hl : prefix s = 7576119) (hr : prefix (reflect s) = 6003259) : Result s winners := by
  have held := held_pair (seed := 786408792069476233915925781) hl hr (by decide) (by decide +kernel)
  exact sound p07_01Tree winners 786408792069476233915925781 0 (by decide +kernel) free held (by simp)

private def p07_02Tree : Tree := (.split 7 (.split 3 (.split 80 (.split 76 (.split 88 (.split 9 (.split 84 .thin .thin) .thin) .thin) (.split 11 .thin .thin)) (.split 82 .thin .thin)) (.split 78 (.split 82 .thin .thin) .thin)) (.split 80 (.split 84 .thin .thin) .thin))

private theorem p07_02 {s : Nat → Bool} (free : Free s 90)
    (hl : prefix s = 7576119) (hr : prefix (reflect s) = 7033703) : Result s winners := by
  have held := held_pair (seed := 813165574716423098465518869) hl hr (by decide) (by decide +kernel)
  exact sound p07_02Tree winners 813165574716423098465518869 0 (by decide +kernel) free held (by simp)

private def p07_03Tree : Tree := (.split 7 (.split 3 (.split 9 (.split 74 (.split 82 (.split 78 (.split 5 (.split 86 (.split 1 .thin .thin) .thin) (.split 1 .thin .thin)) (.split 1 .thin .thin)) (.split 80 .thin .thin)) (.split 72 (.split 1 .thin .thin) .thin)) (.split 74 (.split 82 (.split 80 .thin .thin) .thin) .thin)) (.split 74 (.split 78 (.split 82 (.split 9 .thin .thin) .thin) .thin) .thin)) (.split 80 (.split 82 (.split 5 (.split 74 .thin .thin) .thin) .thin) .thin))

private theorem p07_03 {s : Nat → Bool} (free : Free s 90)
    (hl : prefix s = 7576119) (hr : prefix (reflect s) = 7220461) : Result s winners := by
  have held := held_pair (seed := 668121157137019220332381461) hl hr (by decide) (by decide +kernel)
  exact sound p07_03Tree winners 668121157137019220332381461 0 (by decide +kernel) free held (by simp)

private def p07_04Tree : Tree := (.split 1 (.split 7 (.split 11 (.split 84 (.split 80 (.split 3 (.split 82 .thin .thin) .thin) .thin) .thin) (.split 84 .thin .thin)) (.split 5 (.split 80 .thin .thin) .thin)) (.split 11 (.split 84 .thin .thin) .thin))

private theorem p07_04 {s : Nat → Bool} (free : Free s 90)
    (hl : prefix s = 7576119) (hr : prefix (reflect s) = 7452855) : Result s winners := by
  have held := held_pair (seed := 815458438674081033958458645) hl hr (by decide) (by decide +kernel)
  exact sound p07_04Tree winners 815458438674081033958458645 0 (by decide +kernel) free held (by simp)

private def p07_05Tree : Tree := (.split 7 (.split 86 (.split 1 (.split 11 (.split 82 (.split 3 (.split 78 (.split 88 .thin .thin) .thin) .thin) .thin) (.split 60 .thin .thin)) (.split 11 (.split 78 .thin .thin) .thin)) (.split 1 (.split 11 .thin .thin) .thin)) (.split 86 (.split 78 .thin .thin) .thin))

private theorem p07_05 {s : Nat → Bool} (free : Free s 90)
    (hl : prefix s = 7576119) (hr : prefix (reflect s) = 7461431) : Result s winners := by
  have held := held_pair (seed := 815423014007930483978274069) hl hr (by decide) (by decide +kernel)
  exact sound p07_05Tree winners 815423014007930483978274069 0 (by decide +kernel) free held (by simp)

private def p07_06Tree : Tree := (.split 7 (.split 80 (.split 3 (.split 76 (.split 9 (.split 88 .thin .thin) .thin) .thin) .thin) .thin) (.split 80 .thin .thin))

private theorem p07_06 {s : Nat → Bool} (free : Free s 90)
    (hl : prefix s = 7576119) (hr : prefix (reflect s) = 7562603) : Result s winners := by
  have held := held_pair (seed := 784149556486435961731024149) hl hr (by decide) (by decide +kernel)
  exact sound p07_06Tree winners 784149556486435961731024149 0 (by decide +kernel) free held (by simp)

private def p07_07Tree : Tree := (.split 3 (.split 7 (.split 86 (.split 11 (.split 78 (.split 82 (.split 1 .thin .thin) .thin) .thin) .thin) .thin) (.split 86 .thin .thin)) (.split 82 (.split 9 .thin .thin) .thin))

private theorem p07_07 {s : Nat → Bool} (free : Free s 90)
    (hl : prefix s = 7576119) (hr : prefix (reflect s) = 7576119) : Result s winners := by
  have held := held_pair (seed := 815423011738116271783544085) hl hr (by decide) (by decide +kernel)
  exact sound p07_07Tree winners 815423011738116271783544085 0 (by decide +kernel) free held (by simp)

private def p07_08Tree : Tree := (.split 76 (.split 3 (.split 7 (.split 11 (.split 78 (.split 82 (.split 84 .thin .thin) .thin) .thin) (.split 72 .thin .thin)) (.split 5 (.split 72 .thin .thin) .thin)) (.split 9 (.split 72 (.split 74 .thin .thin) .thin) .thin)) (.split 5 (.split 86 .thin .thin) .thin))

private theorem p07_08 {s : Nat → Bool} (free : Free s 90)
    (hl : prefix s = 7576119) (hr : prefix (reflect s) = 7744743) : Result s winners := by
  have held := held_pair (seed := 813192255489085871436858645) hl hr (by decide) (by decide +kernel)
  exact sound p07_08Tree winners 813192255489085871436858645 0 (by decide +kernel) free held (by simp)

private def p07_09Tree : Tree := (.split 7 (.split 82 (.split 11 (.split 78 (.split 3 (.split 74 (.split 27 (.split 80 (.split 13 .thin .thin) .thin) (.split 80 .thin .thin)) (.split 27 .thin .thin)) (.split 74 (.split 86 .thin .thin) .thin)) (.split 3 (.split 84 .thin .thin) .thin)) (.split 78 (.split 1 (.split 13 .thin .thin) .thin) .thin)) (.split 80 (.split 3 (.split 9 .thin .thin) .thin) .thin)) (.split 80 (.split 82 (.split 11 (.split 84 .thin .thin) .thin) .thin) .thin))

private theorem p07_09 {s : Nat → Bool} (free : Free s 90)
    (hl : prefix s = 7576119) (hr : prefix (reflect s) = 7744749) : Result s winners := by
  have held := held_pair (seed := 668121157135330370472117525) hl hr (by decide) (by decide +kernel)
  exact sound p07_09Tree winners 668121157135330370472117525 0 (by decide +kernel) free held (by simp)

private def p07_10Tree : Tree := (.split 7 (.split 3 (.split 11 (.split 72 (.split 76 (.split 86 (.split 5 .thin .thin) .thin) .thin) (.split 86 .thin .thin)) (.split 72 (.split 76 .thin .thin) .thin)) (.split 72 (.split 9 (.split 74 .thin .thin) .thin) .thin)) (.split 5 (.split 72 (.split 86 .thin .thin) .thin) .thin))

private theorem p07_10 {s : Nat → Bool} (free : Free s 90)
    (hl : prefix s = 7576119) (hr : prefix (reflect s) = 7744967) : Result s winners := by
  have held := held_pair (seed := 812597237312244296139932949) hl hr (by decide) (by decide +kernel)
  exact sound p07_10Tree winners 812597237312244296139932949 0 (by decide +kernel) free held (by simp)

private def p07_11Tree : Tree := (.split 5 (.split 7 (.split 9 (.split 1 (.split 13 (.split 72 .thin .thin) .thin) (.split 72 .thin .thin)) (.split 1 .thin .thin)) (.split 72 .thin .thin)) (.split 7 (.split 78 .thin .thin) .thin))

private theorem p07_11 {s : Nat → Bool} (free : Free s 90)
    (hl : prefix s = 7576119) (hr : prefix (reflect s) = 7769799) : Result s winners := by
  have held := held_pair (seed := 812590145115608707120760085) hl hr (by decide) (by decide +kernel)
  exact sound p07_11Tree winners 812590145115608707120760085 0 (by decide +kernel) free held (by simp)

theorem left7 {s : Nat → Bool} (free : Free s 90) (hl : prefix s = 7576119)
    (membership : prefix (reflect s) ∈ prefixes) : Result s winners := by
  simp only [prefixes, List.mem_cons, List.not_mem_nil, or_false] at membership
  rcases membership with h | h | h | h | h | h | h | h | h | h | h | h
  · exact p07_00 free hl h
  · exact p07_01 free hl h
  · exact p07_02 free hl h
  · exact p07_03 free hl h
  · exact p07_04 free hl h
  · exact p07_05 free hl h
  · exact p07_06 free hl h
  · exact p07_07 free hl h
  · exact p07_08 free hl h
  · exact p07_09 free hl h
  · exact p07_10 free hl h
  · exact p07_11 free hl h

end Erdos142Interval90.Bilateral
