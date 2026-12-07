import BilateralWords

namespace Erdos142Interval90.Bilateral
open FourTermInterval Erdos142Interval90.FourteenPrefixes
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private def p03_00Tree : Tree := (.split 13 (.split 9 (.split 62 (.split 5 (.split 76 (.split 78 (.split 80 (.split 86 .thin .thin) .thin) .thin) (.split 78 .thin .thin)) (.split 76 (.split 80 .thin .thin) .thin)) (.split 5 (.split 1 .thin .thin) .thin)) (.split 62 (.split 76 (.split 7 .thin .thin) .thin) .thin)) (.split 62 (.split 84 (.split 3 .thin .thin) .thin) .thin))

private theorem p03_00 {s : Nat → Bool} (free : Free s 90)
    (hl : prefix s = 7220461) (hr : prefix (reflect s) = 6003255) : Result s winners := by
  have held := held_pair (seed := 815423011740226572877059153) hl hr (by decide) (by decide +kernel)
  exact sound p03_00Tree winners 815423011740226572877059153 0 (by decide +kernel) free held (by simp)

private def p03_01Tree : Tree := (.split 13 (.split 9 (.split 80 (.split 5 (.split 31 (.split 62 (.split 1 (.split 78 .thin .thin) .thin) .thin) (.split 62 .thin .thin)) (.split 62 .thin .thin)) (.split 5 .thin .thin)) (.split 62 (.split 80 .thin .thin) .thin)) (.split 62 (.split 3 .thin .thin) .thin))

private theorem p03_01 {s : Nat → Bool} (free : Free s 90)
    (hl : prefix s = 7220461) (hr : prefix (reflect s) = 6003259) : Result s winners := by
  have held := held_pair (seed := 786408792069475472684110929) hl hr (by decide) (by decide +kernel)
  exact sound p03_01Tree winners 786408792069475472684110929 0 (by decide +kernel) free held (by simp)

private def p03_02Tree : Tree := (.split 7 (.split 11 (.split 15 (.split 62 (.split 76 (.split 31 (.split 88 (.split 3 (.split 74 (.split 78 .thin .thin) .thin) (.split 74 .thin .thin)) (.split 3 .thin .thin)) (.split 74 (.split 86 .thin .thin) .thin)) (.split 3 .thin .thin)) (.split 76 (.split 31 .thin .thin) .thin)) (.split 62 (.split 70 (.split 76 .thin .thin) .thin) .thin)) (.split 76 (.split 15 (.split 62 (.split 88 .thin .thin) .thin) .thin) .thin)) (.split 62 (.split 9 (.split 76 (.split 80 (.split 84 .thin .thin) .thin) .thin) (.split 76 .thin .thin)) (.split 9 .thin .thin)))

private theorem p03_02 {s : Nat → Bool} (free : Free s 90)
    (hl : prefix s = 7220461) (hr : prefix (reflect s) = 7033703) : Result s winners := by
  have held := held_pair (seed := 813165574716422337233704017) hl hr (by decide) (by decide +kernel)
  exact sound p03_02Tree winners 813165574716422337233704017 0 (by decide +kernel) free held (by simp)

private def p03_03Tree : Tree := (.split 13 (.split 9 (.split 62 (.split 5 (.split 76 (.split 80 (.split 84 (.split 27 (.split 1 (.split 19 (.split 82 .thin .thin) (.split 82 .thin .thin)) (.split 19 (.split 82 .thin .thin) (.split 82 .thin .thin))) (.split 19 .thin .thin)) (.split 27 .thin .thin)) (.split 27 (.split 82 .thin .thin) .thin)) (.split 70 (.split 27 (.split 86 .thin .thin) .thin) .thin)) (.split 76 (.split 80 (.split 84 (.split 1 .thin .thin) .thin) .thin) .thin)) (.split 5 (.split 27 (.split 70 (.split 1 .thin .thin) .thin) .thin) .thin)) (.split 62 (.split 76 (.split 80 (.split 84 (.split 7 .thin .thin) .thin) .thin) .thin) .thin)) (.split 80 (.split 84 (.split 19 (.split 3 (.split 62 .thin .thin) .thin) .thin) .thin) .thin))

private theorem p03_03 {s : Nat → Bool} (free : Free s 90)
    (hl : prefix s = 7220461) (hr : prefix (reflect s) = 7220461) : Result s winners := by
  have held := held_pair (seed := 668121157137018459100566609) hl hr (by decide) (by decide +kernel)
  exact sound p03_03Tree winners 668121157137018459100566609 0 (by decide +kernel) free held (by simp)

private def p03_04Tree : Tree := (.split 13 (.split 80 (.split 9 (.split 5 (.split 17 (.split 60 (.split 78 (.split 82 (.split 86 (.split 1 .thin .thin) .thin) (.split 1 .thin .thin)) (.split 82 (.split 1 .thin .thin) .thin)) (.split 82 (.split 1 .thin .thin) .thin)) (.split 84 (.split 82 (.split 15 .thin .thin) .thin) .thin)) (.split 60 (.split 17 (.split 82 (.split 84 .thin .thin) .thin) (.split 82 .thin .thin)) (.split 82 .thin .thin))) (.split 7 (.split 35 (.split 82 (.split 60 .thin .thin) .thin) (.split 82 .thin .thin)) (.split 60 .thin .thin))) (.split 5 (.split 9 (.split 60 (.split 86 .thin .thin) .thin) .thin) (.split 84 .thin .thin))) (.split 84 (.split 80 (.split 3 (.split 60 .thin .thin) .thin) .thin) .thin))

private theorem p03_04 {s : Nat → Bool} (free : Free s 90)
    (hl : prefix s = 7220461) (hr : prefix (reflect s) = 7452855) : Result s winners := by
  have held := held_pair (seed := 815458438674080272726643793) hl hr (by decide) (by decide +kernel)
  exact sound p03_04Tree winners 815458438674080272726643793 0 (by decide +kernel) free held (by simp)

private def p03_05Tree : Tree := (.split 7 (.split 11 (.split 15 (.split 82 (.split 86 (.split 80 (.split 3 (.split 84 (.split 88 (.split 1 .thin (.split 5 .thin (.split 9 .thin .thin))) .thin) (.split 88 .thin .thin)) (.split 88 (.split 78 .thin .thin) .thin)) (.split 3 (.split 9 .thin .thin) .thin)) (.split 3 (.split 80 .thin .thin) .thin)) (.split 84 (.split 3 .thin .thin) .thin)) (.split 62 (.split 82 (.split 86 .thin .thin) .thin) .thin)) (.split 15 (.split 82 (.split 88 (.split 3 .thin .thin) .thin) .thin) (.split 82 .thin .thin))) (.split 9 (.split 80 (.split 86 (.split 15 .thin .thin) .thin) .thin) .thin))

private theorem p03_05 {s : Nat → Bool} (free : Free s 90)
    (hl : prefix s = 7220461) (hr : prefix (reflect s) = 7461431) : Result s winners := by
  have held := held_pair (seed := 815423014007929722746459217) hl hr (by decide) (by decide +kernel)
  exact sound p03_05Tree winners 815423014007929722746459217 0 (by decide +kernel) free held (by simp)

private def p03_06Tree : Tree := (.split 7 (.split 11 (.split 15 (.split 62 (.split 74 (.split 76 (.split 88 (.split 3 (.split 80 .thin .thin) .thin) .thin) (.split 3 .thin .thin)) (.split 76 (.split 88 .thin .thin) .thin)) (.split 3 .thin .thin)) (.split 62 (.split 74 .thin .thin) .thin)) (.split 15 (.split 62 (.split 76 .thin .thin) .thin) .thin)) (.split 80 (.split 9 (.split 62 (.split 15 .thin .thin) .thin) .thin) .thin))

private theorem p03_06 {s : Nat → Bool} (free : Free s 90)
    (hl : prefix s = 7220461) (hr : prefix (reflect s) = 7562603) : Result s winners := by
  have held := held_pair (seed := 784149556486435200499209297) hl hr (by decide) (by decide +kernel)
  exact sound p03_06Tree winners 784149556486435200499209297 0 (by decide +kernel) free held (by simp)

private def p03_07Tree : Tree := (.split 13 (.split 80 (.split 9 (.split 86 (.split 5 (.split 82 (.split 7 (.split 78 (.split 11 .thin .thin) .thin) (.split 78 .thin .thin)) (.split 7 .thin .thin)) (.split 82 (.split 11 .thin .thin) .thin)) (.split 5 (.split 7 .thin .thin) .thin)) (.split 7 (.split 62 (.split 76 .thin .thin) .thin) .thin)) (.split 5 (.split 9 (.split 86 .thin .thin) .thin) .thin)) (.split 62 (.split 84 (.split 3 (.split 80 .thin .thin) .thin) .thin) (.split 3 .thin .thin)))

private theorem p03_07 {s : Nat → Bool} (free : Free s 90)
    (hl : prefix s = 7220461) (hr : prefix (reflect s) = 7576119) : Result s winners := by
  have held := held_pair (seed := 815423011738115510551729233) hl hr (by decide) (by decide +kernel)
  exact sound p03_07Tree winners 815423011738115510551729233 0 (by decide +kernel) free held (by simp)

private def p03_08Tree : Tree := (.split 13 (.split 74 (.split 5 (.split 9 (.split 78 (.split 7 (.split 82 (.split 84 (.split 11 .thin .thin) .thin) (.split 84 .thin .thin)) (.split 82 (.split 84 .thin .thin) .thin)) (.split 7 (.split 86 .thin .thin) .thin)) (.split 78 (.split 7 (.split 82 .thin .thin) .thin) .thin)) (.split 78 (.split 11 (.split 82 (.split 84 .thin .thin) .thin) (.split 82 .thin .thin)) (.split 11 .thin .thin))) (.split 5 (.split 9 (.split 88 (.split 1 .thin .thin) .thin) .thin) (.split 88 .thin .thin))) (.split 60 (.split 3 (.split 74 (.split 78 .thin .thin) .thin) (.split 74 .thin .thin)) (.split 3 .thin .thin)))

private theorem p03_08 {s : Nat → Bool} (free : Free s 90)
    (hl : prefix s = 7220461) (hr : prefix (reflect s) = 7744743) : Result s winners := by
  have held := held_pair (seed := 813192255489085110205043793) hl hr (by decide) (by decide +kernel)
  exact sound p03_08Tree winners 813192255489085110205043793 0 (by decide +kernel) free held (by simp)

private def p03_09Tree : Tree := (.split 13 (.split 27 (.split 74 (.split 84 (.split 5 (.split 9 (.split 80 (.split 7 (.split 76 (.split 11 (.split 82 .thin .thin) (.split 82 .thin .thin)) (.split 11 .thin .thin)) (.split 76 (.split 82 .thin .thin) .thin)) (.split 7 (.split 82 .thin .thin) .thin)) (.split 80 (.split 7 (.split 76 .thin .thin) .thin) .thin)) (.split 80 (.split 11 (.split 76 (.split 82 .thin .thin) .thin) (.split 76 .thin .thin)) (.split 11 .thin .thin))) (.split 5 (.split 9 (.split 7 (.split 78 .thin .thin) .thin) .thin) (.split 11 .thin .thin))) (.split 5 (.split 9 (.split 1 (.split 82 .thin .thin) (.split 82 .thin .thin)) .thin) (.split 9 .thin .thin))) (.split 80 (.split 84 (.split 76 (.split 5 (.split 82 .thin .thin) .thin) .thin) .thin) (.split 82 .thin .thin))) (.split 84 (.split 80 (.split 3 (.split 74 (.split 1 .thin (.split 5 .thin .thin)) .thin) (.split 74 .thin .thin)) .thin) .thin))

private theorem p03_09 {s : Nat → Bool} (free : Free s 90)
    (hl : prefix s = 7220461) (hr : prefix (reflect s) = 7744749) : Result s winners := by
  have held := held_pair (seed := 668121157135329609240302673) hl hr (by decide) (by decide +kernel)
  exact sound p03_09Tree winners 668121157135329609240302673 0 (by decide +kernel) free held (by simp)

private def p03_10Tree : Tree := (.split 13 (.split 5 (.split 9 (.split 17 (.split 76 (.split 86 (.split 1 (.split 3 .thin (.split 7 .thin (.split 11 .thin .thin))) (.split 3 .thin (.split 11 .thin (.split 15 .thin (.split 74 .thin (.split 78 .thin (.split 80 .thin (.split 82 .thin .thin)))))))) (.split 1 .thin .thin)) (.split 86 (.split 1 .thin .thin) .thin)) (.split 86 (.split 76 .thin .thin) .thin)) (.split 7 (.split 74 (.split 86 .thin .thin) .thin) (.split 76 .thin .thin))) (.split 11 (.split 74 (.split 86 (.split 76 .thin .thin) .thin) (.split 86 .thin .thin)) (.split 76 (.split 86 .thin .thin) .thin))) (.split 3 (.split 17 (.split 84 .thin .thin) (.split 5 .thin .thin)) (.split 17 .thin .thin)))

private theorem p03_10 {s : Nat → Bool} (free : Free s 90)
    (hl : prefix s = 7220461) (hr : prefix (reflect s) = 7744967) : Result s winners := by
  have held := held_pair (seed := 812597237312243534908118097) hl hr (by decide) (by decide +kernel)
  exact sound p03_10Tree winners 812597237312243534908118097 0 (by decide +kernel) free held (by simp)

private def p03_11Tree : Tree := (.split 13 (.split 9 (.split 5 (.split 17 (.split 86 (.split 1 (.split 76 .thin .thin) (.split 76 .thin .thin)) (.split 1 .thin .thin)) (.split 86 .thin .thin)) (.split 17 (.split 86 .thin .thin) .thin)) (.split 7 (.split 17 .thin .thin) .thin)) (.split 3 (.split 84 .thin .thin) .thin))

private theorem p03_11 {s : Nat → Bool} (free : Free s 90)
    (hl : prefix s = 7220461) (hr : prefix (reflect s) = 7769799) : Result s winners := by
  have held := held_pair (seed := 812590145115607945888945233) hl hr (by decide) (by decide +kernel)
  exact sound p03_11Tree winners 812590145115607945888945233 0 (by decide +kernel) free held (by simp)

theorem left3 {s : Nat → Bool} (free : Free s 90) (hl : prefix s = 7220461)
    (membership : prefix (reflect s) ∈ prefixes) : Result s winners := by
  simp only [prefixes, List.mem_cons, List.not_mem_nil, or_false] at membership
  rcases membership with h | h | h | h | h | h | h | h | h | h | h | h
  · exact p03_00 free hl h
  · exact p03_01 free hl h
  · exact p03_02 free hl h
  · exact p03_03 free hl h
  · exact p03_04 free hl h
  · exact p03_05 free hl h
  · exact p03_06 free hl h
  · exact p03_07 free hl h
  · exact p03_08 free hl h
  · exact p03_09 free hl h
  · exact p03_10 free hl h
  · exact p03_11 free hl h

end Erdos142Interval90.Bilateral
