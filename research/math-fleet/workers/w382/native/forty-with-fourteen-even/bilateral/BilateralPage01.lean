import BilateralWords

namespace Erdos142Interval90.Bilateral
open FourTermInterval Erdos142Interval90.FourteenPrefixes
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private def p01_00Tree : Tree := (.split 9 (.split 5 (.split 80 (.split 84 (.split 76 (.split 88 (.split 3 .thin .thin) .thin) .thin) .thin) (.split 3 .thin .thin)) (.split 3 .thin .thin)) (.split 76 .thin .thin))

private theorem p01_00 {s : Nat → Bool} (free : Free s 90)
    (hl : prefix s = 6003259) (hr : prefix (reflect s) = 6003255) : Result s winners := by
  have held := held_pair (seed := 815423011740223210940269893) hl hr (by decide) (by decide +kernel)
  exact sound p01_00Tree winners 815423011740223210940269893 0 (by decide +kernel) free held (by simp)

private def p01_01Tree : Tree := (.split 9 (.split 80 (.split 5 (.split 84 (.split 1 (.split 13 (.split 86 .thin .thin) .thin) (.split 76 .thin .thin)) .thin) (.split 84 .thin .thin)) .thin) (.split 80 .thin .thin))

private theorem p01_01 {s : Nat → Bool} (free : Free s 90)
    (hl : prefix s = 6003259) (hr : prefix (reflect s) = 6003259) : Result s winners := by
  have held := held_pair (seed := 786408792069472110747321669) hl hr (by decide) (by decide +kernel)
  exact sound p01_01Tree winners 786408792069472110747321669 0 (by decide +kernel) free held (by simp)

private def p01_02Tree : Tree := (.split 3 (.split 7 (.split 80 (.split 76 (.split 9 (.split 84 .thin .thin) .thin) .thin) .thin) (.split 80 .thin .thin)) (.split 80 (.split 7 .thin .thin) .thin))

private theorem p01_02 {s : Nat → Bool} (free : Free s 90)
    (hl : prefix s = 6003259) (hr : prefix (reflect s) = 7033703) : Result s winners := by
  have held := held_pair (seed := 813165574716418975296914757) hl hr (by decide) (by decide +kernel)
  exact sound p01_02Tree winners 813165574716418975296914757 0 (by decide +kernel) free held (by simp)

private def p01_03Tree : Tree := (.split 58 (.split 9 (.split 76 (.split 80 (.split 3 (.split 84 (.split 5 (.split 27 .thin .thin) .thin) .thin) (.split 84 .thin .thin)) (.split 3 .thin .thin)) (.split 1 .thin .thin)) (.split 74 (.split 82 .thin .thin) .thin)) (.split 3 (.split 7 .thin .thin) .thin))

private theorem p01_03 {s : Nat → Bool} (free : Free s 90)
    (hl : prefix s = 6003259) (hr : prefix (reflect s) = 7220461) : Result s winners := by
  have held := held_pair (seed := 668121157137015097163777349) hl hr (by decide) (by decide +kernel)
  exact sound p01_03Tree winners 668121157137015097163777349 0 (by decide +kernel) free held (by simp)

private def p01_04Tree : Tree := (.split 84 (.split 88 (.split 7 (.split 11 (.split 1 (.split 72 (.split 80 (.split 3 (.split 5 .thin .thin) .thin) .thin) (.split 3 .thin .thin)) (.split 72 (.split 80 .thin .thin) .thin)) (.split 72 (.split 1 .thin .thin) .thin)) (.split 72 (.split 80 (.split 1 .thin .thin) .thin) .thin)) (.split 11 (.split 7 (.split 78 .thin .thin) .thin) .thin)) (.split 82 (.split 1 (.split 11 (.split 7 .thin .thin) .thin) .thin) .thin))

private theorem p01_04 {s : Nat → Bool} (free : Free s 90)
    (hl : prefix s = 6003259) (hr : prefix (reflect s) = 7452855) : Result s winners := by
  have held := held_pair (seed := 815458438674076910789854533) hl hr (by decide) (by decide +kernel)
  exact sound p01_04Tree winners 815458438674076910789854533 0 (by decide +kernel) free held (by simp)

private def p01_05Tree : Tree := (.split 7 (.split 84 (.split 1 (.split 11 (.split 86 (.split 80 (.split 3 (.split 82 (.split 13 .thin .thin) .thin) (.split 82 .thin .thin)) (.split 3 .thin .thin)) (.split 80 .thin .thin)) (.split 86 (.split 82 .thin .thin) .thin)) (.split 80 (.split 86 (.split 11 .thin .thin) .thin) .thin)) (.split 1 (.split 11 (.split 82 .thin .thin) .thin) .thin)) (.split 84 (.split 80 (.split 1 (.split 72 .thin .thin) .thin) .thin) .thin))

private theorem p01_05 {s : Nat → Bool} (free : Free s 90)
    (hl : prefix s = 6003259) (hr : prefix (reflect s) = 7461431) : Result s winners := by
  have held := held_pair (seed := 815423014007926360809669957) hl hr (by decide) (by decide +kernel)
  exact sound p01_05Tree winners 815423014007926360809669957 0 (by decide +kernel) free held (by simp)

private def p01_06Tree : Tree := (.split 58 (.split 80 (.split 3 (.split 7 (.split 76 (.split 88 (.split 9 .thin .thin) .thin) .thin) .thin) (.split 7 .thin .thin)) (.split 3 .thin .thin)) (.split 3 .thin .thin))

private theorem p01_06 {s : Nat → Bool} (free : Free s 90)
    (hl : prefix s = 6003259) (hr : prefix (reflect s) = 7562603) : Result s winners := by
  have held := held_pair (seed := 784149556486431838562420037) hl hr (by decide) (by decide +kernel)
  exact sound p01_06Tree winners 784149556486431838562420037 0 (by decide +kernel) free held (by simp)

private def p01_07Tree : Tree := (.split 3 (.split 80 (.split 7 (.split 84 (.split 11 (.split 76 (.split 88 .thin .thin) .thin) .thin) .thin) (.split 84 .thin .thin)) (.split 86 .thin .thin)) (.split 80 (.split 5 .thin .thin) .thin))

private theorem p01_07 {s : Nat → Bool} (free : Free s 90)
    (hl : prefix s = 6003259) (hr : prefix (reflect s) = 7576119) : Result s winners := by
  have held := held_pair (seed := 815423011738112148614939973) hl hr (by decide) (by decide +kernel)
  exact sound p01_07Tree winners 815423011738112148614939973 0 (by decide +kernel) free held (by simp)

private def p01_08Tree : Tree := (.split 76 (.split 9 (.split 5 (.split 88 (.split 3 (.split 74 .thin .thin) .thin) .thin) (.split 88 .thin .thin)) (.split 88 .thin .thin)) (.split 3 .thin .thin))

private theorem p01_08 {s : Nat → Bool} (free : Free s 90)
    (hl : prefix s = 6003259) (hr : prefix (reflect s) = 7744743) : Result s winners := by
  have held := held_pair (seed := 813192255489081748268254533) hl hr (by decide) (by decide +kernel)
  exact sound p01_08Tree winners 813192255489081748268254533 0 (by decide +kernel) free held (by simp)

private def p01_09Tree : Tree := (.split 9 (.split 76 (.split 80 (.split 84 (.split 1 (.split 5 (.split 13 .thin .thin) .thin) (.split 5 .thin .thin)) (.split 1 .thin .thin)) (.split 1 .thin .thin)) (.split 1 .thin .thin)) (.split 74 (.split 82 .thin .thin) .thin))

private theorem p01_09 {s : Nat → Bool} (free : Free s 90)
    (hl : prefix s = 6003259) (hr : prefix (reflect s) = 7744749) : Result s winners := by
  have held := held_pair (seed := 668121157135326247303513413) hl hr (by decide) (by decide +kernel)
  exact sound p01_09Tree winners 668121157135326247303513413 0 (by decide +kernel) free held (by simp)

private def p01_10Tree : Tree := (.split 9 (.split 13 (.split 5 (.split 64 (.split 76 (.split 86 (.split 1 .thin .thin) .thin) .thin) (.split 76 .thin .thin)) (.split 64 (.split 76 .thin .thin) .thin)) (.split 5 (.split 11 .thin .thin) .thin)) (.split 64 (.split 13 (.split 86 .thin .thin) .thin) .thin))

private theorem p01_10 {s : Nat → Bool} (free : Free s 90)
    (hl : prefix s = 6003259) (hr : prefix (reflect s) = 7744967) : Result s winners := by
  have held := held_pair (seed := 812597237312240172971328837) hl hr (by decide) (by decide +kernel)
  exact sound p01_10Tree winners 812597237312240172971328837 0 (by decide +kernel) free held (by simp)

private def p01_11Tree : Tree := (.split 9 (.split 5 (.split 64 (.split 76 (.split 1 (.split 86 .thin .thin) .thin) .thin) .thin) (.split 13 .thin .thin)) (.split 86 .thin .thin))

private theorem p01_11 {s : Nat → Bool} (free : Free s 90)
    (hl : prefix s = 6003259) (hr : prefix (reflect s) = 7769799) : Result s winners := by
  have held := held_pair (seed := 812590145115604583952155973) hl hr (by decide) (by decide +kernel)
  exact sound p01_11Tree winners 812590145115604583952155973 0 (by decide +kernel) free held (by simp)

theorem left1 {s : Nat → Bool} (free : Free s 90) (hl : prefix s = 6003259)
    (membership : prefix (reflect s) ∈ prefixes) : Result s winners := by
  simp only [prefixes, List.mem_cons, List.not_mem_nil, or_false] at membership
  rcases membership with h | h | h | h | h | h | h | h | h | h | h | h
  · exact p01_00 free hl h
  · exact p01_01 free hl h
  · exact p01_02 free hl h
  · exact p01_03 free hl h
  · exact p01_04 free hl h
  · exact p01_05 free hl h
  · exact p01_06 free hl h
  · exact p01_07 free hl h
  · exact p01_08 free hl h
  · exact p01_09 free hl h
  · exact p01_10 free hl h
  · exact p01_11 free hl h

end Erdos142Interval90.Bilateral
