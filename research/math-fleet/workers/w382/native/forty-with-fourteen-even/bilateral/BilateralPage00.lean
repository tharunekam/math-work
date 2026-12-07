import BilateralWords

namespace Erdos142Interval90.Bilateral
open FourTermInterval Erdos142Interval90.FourteenPrefixes
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private def p00_00Tree : Tree := (.split 5 (.split 9 (.split 80 (.split 84 (.split 1 (.split 13 (.split 82 .thin .thin) .thin) .thin) .thin) (.split 1 .thin .thin)) (.split 76 .thin .thin)) (.split 7 (.split 84 .thin .thin) .thin))

private theorem p00_00 {s : Nat → Bool} (free : Free s 90)
    (hl : prefix s = 6003255) (hr : prefix (reflect s) = 6003255) : Result s winners := by
  have held := held_pair (seed := 815423011740223210940269845) hl hr (by decide) (by decide +kernel)
  exact sound p00_00Tree winners 815423011740223210940269845 0 (by decide +kernel) free held (by simp)

private def p00_01Tree : Tree := (.split 80 (.split 9 (.split 3 (.split 5 (.split 7 (.split 84 (.split 76 .thin .thin) .thin) .thin) (.split 7 .thin .thin)) (.split 86 .thin .thin)) (.split 3 .thin .thin)) (.split 1 .thin .thin))

private theorem p00_01 {s : Nat → Bool} (free : Free s 90)
    (hl : prefix s = 6003255) (hr : prefix (reflect s) = 6003259) : Result s winners := by
  have held := held_pair (seed := 786408792069472110747321621) hl hr (by decide) (by decide +kernel)
  exact sound p00_01Tree winners 786408792069472110747321621 0 (by decide +kernel) free held (by simp)

private def p00_02Tree : Tree := (.split 7 (.split 3 (.split 80 (.split 76 (.split 9 (.split 84 .thin .thin) .thin) .thin) .thin) (.split 78 .thin .thin)) (.split 80 .thin .thin))

private theorem p00_02 {s : Nat → Bool} (free : Free s 90)
    (hl : prefix s = 6003255) (hr : prefix (reflect s) = 7033703) : Result s winners := by
  have held := held_pair (seed := 813165574716418975296914709) hl hr (by decide) (by decide +kernel)
  exact sound p00_02Tree winners 813165574716418975296914709 0 (by decide +kernel) free held (by simp)

private def p00_03Tree : Tree := (.split 7 (.split 3 (.split 74 (.split 9 (.split 76 (.split 80 (.split 82 (.split 1 .thin .thin) .thin) .thin) (.split 5 .thin .thin)) (.split 82 (.split 13 .thin .thin) .thin)) (.split 9 (.split 88 .thin .thin) .thin)) (.split 74 (.split 78 (.split 82 .thin .thin) .thin) .thin)) (.split 80 (.split 84 (.split 5 .thin .thin) .thin) .thin))

private theorem p00_03 {s : Nat → Bool} (free : Free s 90)
    (hl : prefix s = 6003255) (hr : prefix (reflect s) = 7220461) : Result s winners := by
  have held := held_pair (seed := 668121157137015097163777301) hl hr (by decide) (by decide +kernel)
  exact sound p00_03Tree winners 668121157137015097163777301 0 (by decide +kernel) free held (by simp)

private def p00_04Tree : Tree := (.split 1 (.split 84 (.split 7 (.split 11 (.split 88 (.split 72 (.split 80 (.split 3 (.split 5 .thin .thin) .thin) .thin) (.split 3 .thin .thin)) (.split 78 .thin .thin)) (.split 88 (.split 72 .thin .thin) .thin)) (.split 5 (.split 72 (.split 80 .thin .thin) .thin) .thin)) (.split 82 (.split 11 (.split 7 .thin .thin) .thin) .thin)) (.split 84 (.split 11 (.split 72 (.split 80 .thin .thin) .thin) .thin) .thin))

private theorem p00_04 {s : Nat → Bool} (free : Free s 90)
    (hl : prefix s = 6003255) (hr : prefix (reflect s) = 7452855) : Result s winners := by
  have held := held_pair (seed := 815458438674076910789854485) hl hr (by decide) (by decide +kernel)
  exact sound p00_04Tree winners 815458438674076910789854485 0 (by decide +kernel) free held (by simp)

private def p00_05Tree : Tree := (.split 7 (.split 84 (.split 1 (.split 11 (.split 86 (.split 80 (.split 3 (.split 82 (.split 13 .thin .thin) .thin) (.split 82 .thin .thin)) (.split 3 .thin .thin)) (.split 80 .thin .thin)) (.split 86 (.split 82 .thin .thin) .thin)) (.split 80 (.split 86 (.split 11 .thin .thin) .thin) .thin)) (.split 1 (.split 11 (.split 82 .thin .thin) .thin) .thin)) (.split 84 (.split 5 (.split 80 .thin .thin) .thin) .thin))

private theorem p00_05 {s : Nat → Bool} (free : Free s 90)
    (hl : prefix s = 6003255) (hr : prefix (reflect s) = 7461431) : Result s winners := by
  have held := held_pair (seed := 815423014007926360809669909) hl hr (by decide) (by decide +kernel)
  exact sound p00_05Tree winners 815423014007926360809669909 0 (by decide +kernel) free held (by simp)

private def p00_06Tree : Tree := (.split 7 (.split 80 (.split 3 (.split 13 (.split 78 (.split 11 (.split 74 .thin .thin) .thin) .thin) (.split 9 .thin .thin)) (.split 78 .thin .thin)) (.split 13 .thin .thin)) (.split 80 (.split 3 .thin .thin) .thin))

private theorem p00_06 {s : Nat → Bool} (free : Free s 90)
    (hl : prefix s = 6003255) (hr : prefix (reflect s) = 7562603) : Result s winners := by
  have held := held_pair (seed := 784149556486431838562419989) hl hr (by decide) (by decide +kernel)
  exact sound p00_06Tree winners 784149556486431838562419989 0 (by decide +kernel) free held (by simp)

private def p00_07Tree : Tree := (.split 3 (.split 7 (.split 80 (.split 84 (.split 11 (.split 76 (.split 88 .thin .thin) .thin) .thin) .thin) .thin) (.split 80 .thin .thin)) (.split 80 (.split 9 .thin .thin) .thin))

private theorem p00_07 {s : Nat → Bool} (free : Free s 90)
    (hl : prefix s = 6003255) (hr : prefix (reflect s) = 7576119) : Result s winners := by
  have held := held_pair (seed := 815423011738112148614939925) hl hr (by decide) (by decide +kernel)
  exact sound p00_07Tree winners 815423011738112148614939925 0 (by decide +kernel) free held (by simp)

private def p00_08Tree : Tree := (.split 76 (.split 3 (.split 7 (.split 11 (.split 88 (.split 78 .thin .thin) .thin) .thin) (.split 5 .thin .thin)) (.split 9 (.split 74 .thin .thin) .thin)) (.split 5 .thin .thin))

private theorem p00_08 {s : Nat → Bool} (free : Free s 90)
    (hl : prefix s = 6003255) (hr : prefix (reflect s) = 7744743) : Result s winners := by
  have held := held_pair (seed := 813192255489081748268254485) hl hr (by decide) (by decide +kernel)
  exact sound p00_08Tree winners 813192255489081748268254485 0 (by decide +kernel) free held (by simp)

private def p00_09Tree : Tree := (.split 7 (.split 74 (.split 3 (.split 9 (.split 76 (.split 80 (.split 82 .thin .thin) .thin) .thin) (.split 82 .thin .thin)) (.split 9 (.split 82 .thin .thin) .thin)) (.split 3 (.split 9 .thin .thin) .thin)) (.split 80 (.split 84 .thin .thin) .thin))

private theorem p00_09 {s : Nat → Bool} (free : Free s 90)
    (hl : prefix s = 6003255) (hr : prefix (reflect s) = 7744749) : Result s winners := by
  have held := held_pair (seed := 668121157135326247303513365) hl hr (by decide) (by decide +kernel)
  exact sound p00_09Tree winners 668121157135326247303513365 0 (by decide +kernel) free held (by simp)

private def p00_10Tree : Tree := (.split 7 (.split 3 (.split 11 (.split 76 (.split 86 (.split 5 .thin .thin) .thin) .thin) (.split 13 .thin .thin)) (.split 9 (.split 74 .thin .thin) .thin)) (.split 5 (.split 86 .thin .thin) .thin))

private theorem p00_10 {s : Nat → Bool} (free : Free s 90)
    (hl : prefix s = 6003255) (hr : prefix (reflect s) = 7744967) : Result s winners := by
  have held := held_pair (seed := 812597237312240172971328789) hl hr (by decide) (by decide +kernel)
  exact sound p00_10Tree winners 812597237312240172971328789 0 (by decide +kernel) free held (by simp)

private def p00_11Tree : Tree := (.split 5 (.split 7 (.split 9 (.split 1 (.split 13 .thin .thin) .thin) .thin) .thin) (.split 7 .thin .thin))

private theorem p00_11 {s : Nat → Bool} (free : Free s 90)
    (hl : prefix s = 6003255) (hr : prefix (reflect s) = 7769799) : Result s winners := by
  have held := held_pair (seed := 812590145115604583952155925) hl hr (by decide) (by decide +kernel)
  exact sound p00_11Tree winners 812590145115604583952155925 0 (by decide +kernel) free held (by simp)

theorem left0 {s : Nat → Bool} (free : Free s 90) (hl : prefix s = 6003255)
    (membership : prefix (reflect s) ∈ prefixes) : Result s winners := by
  simp only [prefixes, List.mem_cons, List.not_mem_nil, or_false] at membership
  rcases membership with h | h | h | h | h | h | h | h | h | h | h | h
  · exact p00_00 free hl h
  · exact p00_01 free hl h
  · exact p00_02 free hl h
  · exact p00_03 free hl h
  · exact p00_04 free hl h
  · exact p00_05 free hl h
  · exact p00_06 free hl h
  · exact p00_07 free hl h
  · exact p00_08 free hl h
  · exact p00_09 free hl h
  · exact p00_10 free hl h
  · exact p00_11 free hl h

end Erdos142Interval90.Bilateral
