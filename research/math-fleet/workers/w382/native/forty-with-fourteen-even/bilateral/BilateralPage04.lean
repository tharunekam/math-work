import BilateralWords

namespace Erdos142Interval90.Bilateral
open FourTermInterval Erdos142Interval90.FourteenPrefixes
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private def p04_00Tree : Tree := (.split 1 (.split 5 (.split 82 (.split 9 (.split 17 (.split 78 (.split 86 (.split 88 (.split 3 .thin .thin) .thin) .thin) (.split 86 .thin .thin)) (.split 78 (.split 86 .thin .thin) .thin)) (.split 86 (.split 3 .thin .thin) .thin)) (.split 9 (.split 17 .thin .thin) .thin)) (.split 82 (.split 9 (.split 60 .thin .thin) .thin) .thin)) (.split 78 (.split 5 (.split 9 (.split 82 .thin .thin) .thin) .thin) .thin))

private theorem p04_00 {s : Nat → Bool} (free : Free s 90)
    (hl : prefix s = 7452855) (hr : prefix (reflect s) = 6003255) : Result s winners := by
  have held := held_pair (seed := 815423011740227316995867925) hl hr (by decide) (by decide +kernel)
  exact sound p04_00Tree winners 815423011740227316995867925 0 (by decide +kernel) free held (by simp)

private def p04_01Tree : Tree := (.split 1 (.split 5 (.split 9 (.split 82 (.split 17 (.split 78 (.split 86 (.split 88 (.split 3 .thin .thin) .thin) .thin) (.split 86 .thin .thin)) (.split 78 (.split 86 .thin .thin) .thin)) (.split 17 (.split 86 .thin .thin) .thin)) (.split 82 (.split 86 (.split 3 .thin .thin) .thin) .thin)) (.split 7 (.split 60 (.split 9 .thin .thin) .thin) .thin)) (.split 78 (.split 5 (.split 82 (.split 9 .thin .thin) .thin) .thin) .thin))

private theorem p04_01 {s : Nat → Bool} (free : Free s 90)
    (hl : prefix s = 7452855) (hr : prefix (reflect s) = 6003259) : Result s winners := by
  have held := held_pair (seed := 786408792069476216802919701) hl hr (by decide) (by decide +kernel)
  exact sound p04_01Tree winners 786408792069476216802919701 0 (by decide +kernel) free held (by simp)

private def p04_02Tree : Tree := (.split 7 (.split 60 (.split 3 (.split 9 (.split 76 (.split 80 (.split 88 (.split 11 (.split 84 (.split 13 .thin .thin) .thin) (.split 84 .thin .thin)) (.split 11 .thin .thin)) (.split 88 (.split 31 .thin .thin) .thin)) (.split 5 (.split 31 (.split 74 .thin .thin) .thin) (.split 84 .thin .thin))) (.split 74 (.split 76 (.split 86 (.split 5 .thin .thin) .thin) (.split 86 .thin .thin)) (.split 76 (.split 88 .thin .thin) .thin))) (.split 9 (.split 82 (.split 31 (.split 78 (.split 88 .thin .thin) .thin) (.split 78 .thin .thin)) (.split 31 .thin .thin)) (.split 82 (.split 13 .thin .thin) .thin))) (.split 3 (.split 5 (.split 9 (.split 74 (.split 76 .thin .thin) .thin) (.split 74 .thin .thin)) (.split 19 (.split 76 .thin .thin) .thin)) (.split 9 (.split 82 .thin .thin) .thin))) (.split 5 (.split 60 (.split 84 (.split 78 .thin .thin) .thin) .thin) (.split 60 .thin .thin)))

private theorem p04_02 {s : Nat → Bool} (free : Free s 90)
    (hl : prefix s = 7452855) (hr : prefix (reflect s) = 7033703) : Result s winners := by
  have held := held_pair (seed := 813165574716423081352512789) hl hr (by decide) (by decide +kernel)
  exact sound p04_02Tree winners 813165574716423081352512789 0 (by decide +kernel) free held (by simp)

private def p04_03Tree : Tree := (.split 76 (.split 9 (.split 5 (.split 72 (.split 74 (.split 1 (.split 29 (.split 80 (.split 82 (.split 7 .thin .thin) .thin) (.split 82 .thin .thin)) (.split 80 (.split 82 .thin .thin) .thin)) (.split 29 (.split 80 (.split 82 .thin .thin) .thin) (.split 80 .thin .thin))) (.split 1 (.split 29 (.split 7 .thin .thin) .thin) (.split 29 .thin .thin))) (.split 74 (.split 1 (.split 86 (.split 7 .thin .thin) .thin) (.split 86 .thin .thin)) (.split 1 .thin .thin))) (.split 72 (.split 84 (.split 7 (.split 82 .thin .thin) .thin) .thin) (.split 7 .thin .thin))) (.split 5 (.split 84 (.split 80 (.split 1 .thin .thin) .thin) .thin) (.split 84 .thin .thin))) (.split 5 (.split 9 (.split 86 (.split 19 .thin .thin) .thin) .thin) .thin))

private theorem p04_03 {s : Nat → Bool} (free : Free s 90)
    (hl : prefix s = 7452855) (hr : prefix (reflect s) = 7220461) : Result s winners := by
  have held := held_pair (seed := 668121157137019203219375381) hl hr (by decide) (by decide +kernel)
  exact sound p04_03Tree winners 668121157137019203219375381 0 (by decide +kernel) free held (by simp)

private def p04_04Tree : Tree := (.split 1 (.split 82 (.split 5 (.split 9 (.split 84 (.split 13 (.split 19 (.split 50 (.split 80 .thin .thin) .thin) (.split 50 .thin .thin)) (.split 50 (.split 80 .thin .thin) .thin)) (.split 13 (.split 19 .thin .thin) .thin)) (.split 84 (.split 50 (.split 80 .thin .thin) .thin) .thin)) (.split 19 (.split 7 (.split 50 (.split 78 .thin .thin) .thin) (.split 50 .thin .thin)) (.split 50 .thin .thin))) (.split 5 (.split 84 (.split 9 (.split 39 .thin .thin) .thin) .thin) (.split 19 .thin .thin))) (.split 5 (.split 9 (.split 39 (.split 76 (.split 78 .thin .thin) .thin) (.split 76 .thin .thin)) (.split 76 (.split 78 .thin .thin) .thin)) (.split 9 (.split 39 (.split 76 .thin .thin) .thin) (.split 76 .thin .thin))))

private theorem p04_04 {s : Nat → Bool} (free : Free s 90)
    (hl : prefix s = 7452855) (hr : prefix (reflect s) = 7452855) : Result s winners := by
  have held := held_pair (seed := 815458438674081016845452565) hl hr (by decide) (by decide +kernel)
  exact sound p04_04Tree winners 815458438674081016845452565 0 (by decide +kernel) free held (by simp)

private def p04_05Tree : Tree := (.split 82 (.split 88 (.split 1 (.split 5 (.split 9 (.split 78 (.split 13 (.split 50 (.split 84 (.split 19 .thin .thin) .thin) (.split 84 .thin .thin)) (.split 50 (.split 84 .thin .thin) .thin)) (.split 13 (.split 19 .thin .thin) .thin)) (.split 78 (.split 50 (.split 84 .thin .thin) .thin) .thin)) (.split 78 (.split 7 (.split 19 (.split 50 .thin .thin) .thin) (.split 50 .thin .thin)) (.split 7 .thin .thin))) (.split 78 (.split 86 (.split 9 (.split 39 (.split 5 .thin .thin) .thin) (.split 13 .thin .thin)) (.split 9 .thin .thin)) (.split 5 (.split 9 .thin .thin) .thin))) (.split 3 (.split 7 (.split 11 (.split 78 .thin .thin) .thin) (.split 78 .thin .thin)) (.split 7 (.split 9 .thin .thin) .thin))) (.split 3 (.split 5 (.split 70 (.split 84 .thin .thin) .thin) (.split 70 .thin .thin)) (.split 9 .thin .thin)))

private theorem p04_05 {s : Nat → Bool} (free : Free s 90)
    (hl : prefix s = 7452855) (hr : prefix (reflect s) = 7461431) : Result s winners := by
  have held := held_pair (seed := 815423014007930466865267989) hl hr (by decide) (by decide +kernel)
  exact sound p04_05Tree winners 815423014007930466865267989 0 (by decide +kernel) free held (by simp)

private def p04_06Tree : Tree := (.split 78 (.split 7 (.split 3 (.split 80 (.split 9 (.split 60 (.split 82 (.split 5 .thin .thin) .thin) (.split 82 .thin .thin)) (.split 60 (.split 74 .thin .thin) .thin)) (.split 9 (.split 82 .thin .thin) .thin)) (.split 86 (.split 9 (.split 82 .thin .thin) .thin) .thin)) (.split 5 (.split 86 (.split 74 .thin .thin) .thin) .thin)) (.split 3 (.split 7 (.split 5 .thin .thin) .thin) .thin))

private theorem p04_06 {s : Nat → Bool} (free : Free s 90)
    (hl : prefix s = 7452855) (hr : prefix (reflect s) = 7562603) : Result s winners := by
  have held := held_pair (seed := 784149556486435944618018069) hl hr (by decide) (by decide +kernel)
  exact sound p04_06Tree winners 784149556486435944618018069 0 (by decide +kernel) free held (by simp)

private def p04_07Tree : Tree := (.split 82 (.split 5 (.split 9 (.split 88 (.split 78 (.split 1 (.split 84 .thin .thin) .thin) .thin) .thin) (.split 86 .thin .thin)) (.split 7 (.split 78 .thin .thin) .thin)) (.split 3 (.split 9 .thin .thin) .thin))

private theorem p04_07 {s : Nat → Bool} (free : Free s 90)
    (hl : prefix s = 7452855) (hr : prefix (reflect s) = 7576119) : Result s winners := by
  have held := held_pair (seed := 815423011738116254670538005) hl hr (by decide) (by decide +kernel)
  exact sound p04_07Tree winners 815423011738116254670538005 0 (by decide +kernel) free held (by simp)

private def p04_08Tree : Tree := (.split 76 (.split 9 (.split 72 (.split 5 (.split 1 (.split 74 (.split 86 (.split 7 (.split 78 .thin .thin) (.split 78 .thin .thin)) (.split 7 .thin .thin)) (.split 88 (.split 7 .thin .thin) .thin)) (.split 74 (.split 86 (.split 78 .thin .thin) .thin) (.split 88 .thin .thin))) (.split 7 (.split 84 (.split 88 .thin .thin) .thin) (.split 84 .thin .thin))) (.split 5 (.split 7 (.split 74 .thin .thin) .thin) (.split 7 .thin .thin))) (.split 3 (.split 72 (.split 84 (.split 88 .thin .thin) .thin) (.split 84 .thin .thin)) (.split 84 .thin .thin))) (.split 3 (.split 5 (.split 9 (.split 86 .thin .thin) .thin) (.split 86 .thin .thin)) (.split 9 .thin .thin)))

private theorem p04_08 {s : Nat → Bool} (free : Free s 90)
    (hl : prefix s = 7452855) (hr : prefix (reflect s) = 7744743) : Result s winners := by
  have held := held_pair (seed := 813192255489085854323852565) hl hr (by decide) (by decide +kernel)
  exact sound p04_08Tree winners 813192255489085854323852565 0 (by decide +kernel) free held (by simp)

private def p04_09Tree : Tree := (.split 76 (.split 9 (.split 72 (.split 80 (.split 84 (.split 1 (.split 5 (.split 7 (.split 11 .thin .thin) (.split 11 .thin .thin)) (.split 7 .thin .thin)) (.split 11 (.split 82 .thin .thin) .thin)) (.split 1 (.split 5 .thin .thin) .thin)) (.split 1 (.split 82 .thin .thin) .thin)) (.split 74 (.split 5 (.split 7 .thin .thin) .thin) .thin)) (.split 3 (.split 80 (.split 82 (.split 84 .thin .thin) .thin) .thin) (.split 84 .thin .thin))) (.split 3 (.split 5 (.split 9 (.split 86 .thin .thin) .thin) (.split 9 .thin .thin)) (.split 9 .thin .thin)))

private theorem p04_09 {s : Nat → Bool} (free : Free s 90)
    (hl : prefix s = 7452855) (hr : prefix (reflect s) = 7744749) : Result s winners := by
  have held := held_pair (seed := 668121157135330353359111445) hl hr (by decide) (by decide +kernel)
  exact sound p04_09Tree winners 668121157135330353359111445 0 (by decide +kernel) free held (by simp)

private def p04_10Tree : Tree := (.split 72 (.split 7 (.split 5 (.split 9 (.split 76 (.split 86 (.split 1 (.split 11 (.split 3 .thin (.split 13 .thin (.split 19 .thin (.split 54 .thin (.split 74 .thin (.split 78 .thin (.split 80 .thin (.split 82 .thin .thin)))))))) (.split 3 .thin (.split 13 .thin (.split 19 .thin (.split 54 .thin (.split 78 .thin (.split 80 .thin (.split 82 .thin .thin)))))))) (.split 11 (.split 13 .thin (.split 19 .thin (.split 54 .thin (.split 74 .thin (.split 78 .thin (.split 80 .thin (.split 82 .thin .thin))))))) (.split 13 .thin (.split 19 .thin (.split 54 .thin (.split 78 .thin (.split 80 .thin (.split 82 .thin .thin)))))))) (.split 1 (.split 11 .thin .thin) (.split 11 .thin .thin))) (.split 86 (.split 1 .thin .thin) .thin)) (.split 76 (.split 86 (.split 1 .thin .thin) .thin) (.split 86 .thin .thin))) (.split 76 (.split 9 (.split 86 (.enclosed 1146581884464731465630377271) .thin) (.split 86 .thin .thin)) (.split 86 .thin .thin))) (.split 5 (.split 86 (.split 11 (.split 3 .thin (.split 19 .thin (.split 54 .thin (.split 74 .thin (.split 78 .thin (.split 80 .thin (.split 82 .thin .thin))))))) (.split 3 .thin (.split 19 .thin (.split 54 .thin (.split 78 .thin (.split 80 .thin (.split 82 .thin .thin))))))) (.split 11 .thin .thin)) (.split 86 .thin .thin))) (.split 7 (.split 5 (.split 9 (.split 86 .thin .thin) .thin) (.split 86 .thin .thin)) .thin))

private theorem p04_10 {s : Nat → Bool} (free : Free s 90)
    (hl : prefix s = 7452855) (hr : prefix (reflect s) = 7744967) : Result s winners := by
  have held := held_pair (seed := 812597237312244279026926869) hl hr (by decide) (by decide +kernel)
  exact sound p04_10Tree winners 812597237312244279026926869 0 (by decide +kernel) free held (by simp)

private def p04_11Tree : Tree := (.split 5 (.split 7 (.split 9 (.split 72 (.split 1 (.split 86 (.split 76 .thin .thin) .thin) (.split 76 .thin .thin)) (.split 86 .thin .thin)) (.split 1 (.split 72 .thin .thin) .thin)) (.split 72 (.split 86 .thin .thin) .thin)) (.split 7 (.split 78 (.split 1 .thin .thin) .thin) .thin))

private theorem p04_11 {s : Nat → Bool} (free : Free s 90)
    (hl : prefix s = 7452855) (hr : prefix (reflect s) = 7769799) : Result s winners := by
  have held := held_pair (seed := 812590145115608690007754005) hl hr (by decide) (by decide +kernel)
  exact sound p04_11Tree winners 812590145115608690007754005 0 (by decide +kernel) free held (by simp)

theorem left4 {s : Nat → Bool} (free : Free s 90) (hl : prefix s = 7452855)
    (membership : prefix (reflect s) ∈ prefixes) : Result s winners := by
  simp only [prefixes, List.mem_cons, List.not_mem_nil, or_false] at membership
  rcases membership with h | h | h | h | h | h | h | h | h | h | h | h
  · exact p04_00 free hl h
  · exact p04_01 free hl h
  · exact p04_02 free hl h
  · exact p04_03 free hl h
  · exact p04_04 free hl h
  · exact p04_05 free hl h
  · exact p04_06 free hl h
  · exact p04_07 free hl h
  · exact p04_08 free hl h
  · exact p04_09 free hl h
  · exact p04_10 free hl h
  · exact p04_11 free hl h

end Erdos142Interval90.Bilateral
