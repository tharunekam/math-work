import BilateralWords

namespace Erdos142Interval90.Bilateral
open FourTermInterval Erdos142Interval90.FourteenPrefixes
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private def p02_00Tree : Tree := (.split 82 (.split 9 (.split 86 (.split 13 (.split 1 (.split 5 .thin .thin) .thin) .thin) .thin) (.split 86 .thin .thin)) (.split 9 .thin .thin))

private theorem p02_00 {s : Nat → Bool} (free : Free s 90)
    (hl : prefix s = 7033703) (hr : prefix (reflect s) = 6003255) : Result s winners := by
  have held := held_pair (seed := 815423011740226508665721877) hl hr (by decide) (by decide +kernel)
  exact sound p02_00Tree winners 815423011740226508665721877 0 (by decide +kernel) free held (by simp)

private def p02_01Tree : Tree := (.split 9 (.split 80 (.split 1 (.split 5 (.split 13 (.split 82 .thin .thin) .thin) .thin) (.split 86 .thin .thin)) (.split 1 .thin .thin)) (.split 86 (.split 1 .thin .thin) .thin))

private theorem p02_01 {s : Nat → Bool} (free : Free s 90)
    (hl : prefix s = 7033703) (hr : prefix (reflect s) = 6003259) : Result s winners := by
  have held := held_pair (seed := 786408792069475408472773653) hl hr (by decide) (by decide +kernel)
  exact sound p02_01Tree winners 786408792069475408472773653 0 (by decide +kernel) free held (by simp)

private def p02_02Tree : Tree := (.split 7 (.split 5 (.split 9 (.split 76 (.split 80 (.split 84 (.split 1 .thin .thin) .thin) .thin) (.split 84 .thin .thin)) (.split 82 (.split 74 .thin .thin) .thin)) (.split 11 (.split 76 (.split 78 .thin .thin) .thin) .thin)) (.split 5 (.split 9 (.split 80 .thin .thin) .thin) .thin))

private theorem p02_02 {s : Nat → Bool} (free : Free s 90)
    (hl : prefix s = 7033703) (hr : prefix (reflect s) = 7033703) : Result s winners := by
  have held := held_pair (seed := 813165574716422273022366741) hl hr (by decide) (by decide +kernel)
  exact sound p02_02Tree winners 813165574716422273022366741 0 (by decide +kernel) free held (by simp)

private def p02_03Tree : Tree := (.split 1 (.split 13 (.split 58 (.split 74 (.split 9 (.split 3 (.split 82 (.split 5 (.split 78 (.split 86 .thin .thin) .thin) (.split 78 .thin .thin)) (.split 5 .thin .thin)) (.split 82 (.split 86 .thin .thin) .thin)) (.split 82 (.split 86 .thin .thin) .thin)) (.split 9 (.split 3 .thin .thin) .thin)) (.split 5 (.split 9 (.split 27 .thin .thin) .thin) .thin)) (.split 5 (.split 78 (.split 80 (.split 84 .thin .thin) .thin) .thin) .thin)) (.split 74 (.split 78 (.split 13 (.split 9 (.split 58 .thin .thin) .thin) .thin) .thin) .thin))

private theorem p02_03 {s : Nat → Bool} (free : Free s 90)
    (hl : prefix s = 7033703) (hr : prefix (reflect s) = 7220461) : Result s winners := by
  have held := held_pair (seed := 668121157137018394889229333) hl hr (by decide) (by decide +kernel)
  exact sound p02_03Tree winners 668121157137018394889229333 0 (by decide +kernel) free held (by simp)

private def p02_04Tree : Tree := (.split 82 (.split 1 (.split 11 (.split 5 (.split 58 (.split 84 (.split 7 (.split 80 (.split 88 (.split 3 .thin .thin) .thin) (.split 88 .thin .thin)) (.split 3 (.split 9 .thin .thin) (.split 9 .thin .thin))) (.split 7 (.split 3 .thin .thin) .thin)) (.split 7 (.split 9 (.split 86 .thin .thin) .thin) (.split 9 .thin .thin))) (.split 58 (.split 7 (.split 78 (.split 9 .thin .thin) .thin) (.split 78 .thin .thin)) (.split 7 .thin .thin))) (.split 5 (.split 58 (.split 84 (.split 7 .thin .thin) .thin) (.split 86 .thin .thin)) (.split 58 .thin .thin))) (.split 9 (.split 78 (.split 86 (.split 11 (.split 5 .thin .thin) .thin) .thin) (.split 5 .thin .thin)) (.split 5 (.split 58 .thin .thin) .thin))) (.split 1 (.split 5 (.split 9 (.split 11 .thin .thin) .thin) .thin) (.split 9 .thin .thin)))

private theorem p02_04 {s : Nat → Bool} (free : Free s 90)
    (hl : prefix s = 7033703) (hr : prefix (reflect s) = 7452855) : Result s winners := by
  have held := held_pair (seed := 815458438674080208515306517) hl hr (by decide) (by decide +kernel)
  exact sound p02_04Tree winners 815458438674080208515306517 0 (by decide +kernel) free held (by simp)

private def p02_05Tree : Tree := (.split 7 (.split 11 (.split 15 (.split 86 (.split 1 (.split 82 (.split 3 (.split 78 (.split 9 (.split 13 .thin .thin) (.split 13 .thin .thin)) (.split 13 .thin .thin)) (.split 78 (.split 9 .thin .thin) .thin)) (.split 3 (.split 84 .thin .thin) .thin)) (.split 82 (.split 78 (.split 9 .thin .thin) .thin) .thin)) (.split 1 (.split 29 (.split 80 .thin .thin) .thin) .thin)) (.split 1 (.split 82 (.split 29 (.split 86 .thin .thin) .thin) .thin) (.split 82 .thin .thin))) (.split 86 (.split 15 (.split 1 (.split 82 (.split 3 .thin .thin) .thin) (.split 82 .thin .thin)) (.split 1 .thin .thin)) (.split 1 .thin .thin))) (.split 15 (.split 11 (.split 84 (.split 3 (.split 86 .thin .thin) .thin) .thin) (.split 86 .thin .thin)) (.split 11 .thin .thin)))

private theorem p02_05 {s : Nat → Bool} (free : Free s 90)
    (hl : prefix s = 7033703) (hr : prefix (reflect s) = 7461431) : Result s winners := by
  have held := held_pair (seed := 815423014007929658535121941) hl hr (by decide) (by decide +kernel)
  exact sound p02_05Tree winners 815423014007929658535121941 0 (by decide +kernel) free held (by simp)

private def p02_06Tree : Tree := (.split 78 (.split 7 (.split 11 (.split 82 (.split 3 (.split 15 (.split 80 (.split 13 (.split 1 (.split 58 .thin .thin) (.split 58 .thin .thin)) (.split 1 .thin .thin)) (.split 13 .thin .thin)) (.split 80 (.split 13 .thin .thin) .thin)) (.split 80 (.split 13 (.split 15 .thin .thin) .thin) .thin)) (.split 15 (.split 74 (.split 86 .thin .thin) .thin) .thin)) (.split 82 (.split 3 (.split 15 (.split 58 .thin .thin) .thin) (.split 84 .thin .thin)) (.split 5 .thin .thin))) (.split 80 (.split 15 (.split 3 (.split 9 .thin .thin) (.split 9 .thin .thin)) .thin) .thin)) (.split 25 (.split 1 (.split 5 (.split 7 .thin .thin) .thin) .thin) .thin))

private theorem p02_06 {s : Nat → Bool} (free : Free s 90)
    (hl : prefix s = 7033703) (hr : prefix (reflect s) = 7562603) : Result s winners := by
  have held := held_pair (seed := 784149556486435136287872021) hl hr (by decide) (by decide +kernel)
  exact sound p02_06Tree winners 784149556486435136287872021 0 (by decide +kernel) free held (by simp)

private def p02_07Tree : Tree := (.split 82 (.split 9 (.split 86 (.split 1 (.split 13 (.split 5 (.split 78 .thin .thin) .thin) .thin) (.split 11 .thin .thin)) (.split 1 .thin .thin)) (.split 1 (.split 86 .thin .thin) .thin)) (.split 9 (.split 5 .thin .thin) .thin))

private theorem p02_07 {s : Nat → Bool} (free : Free s 90)
    (hl : prefix s = 7033703) (hr : prefix (reflect s) = 7576119) : Result s winners := by
  have held := held_pair (seed := 815423011738115446340391957) hl hr (by decide) (by decide +kernel)
  exact sound p02_07Tree winners 815423011738115446340391957 0 (by decide +kernel) free held (by simp)

private def p02_08Tree : Tree := (.split 82 (.split 11 (.split 70 (.split 78 (.split 3 (.split 7 (.split 15 (.split 58 (.split 13 (.split 74 (.split 86 (.split 1 .thin (.split 5 .thin (.split 9 .thin (.split 25 .thin (.split 33 .thin (.split 68 .thin (.split 76 .thin (.split 80 .thin (.split 84 .thin .thin))))))))) .thin) (.split 86 .thin .thin)) (.split 84 (.split 1 .thin (.split 5 .thin .thin)) .thin)) (.split 84 (.split 88 .thin .thin) .thin)) (.split 58 (.split 13 (.split 74 .thin .thin) .thin) .thin)) (.split 15 (.split 58 (.split 74 (.split 86 .thin .thin) .thin) .thin) (.split 58 .thin .thin))) (.split 13 (.split 58 (.split 15 (.split 74 (.split 86 .thin .thin) .thin) (.split 74 .thin .thin)) (.split 15 .thin .thin)) (.split 15 (.split 58 .thin .thin) .thin))) (.split 7 (.split 15 (.split 84 (.split 88 .thin .thin) .thin) (.split 84 .thin .thin)) (.split 15 .thin .thin))) (.split 76 (.split 3 (.split 15 (.split 78 (.split 88 .thin .thin) .thin) .thin) (.split 15 .thin .thin)) (.split 15 .thin .thin))) (.split 70 (.split 58 (.split 3 (.split 78 (.split 86 (.split 1 .thin .thin) .thin) (.split 86 .thin .thin)) (.split 86 .thin .thin)) (.split 1 .thin .thin)) (.split 78 .thin .thin))) (.split 11 (.split 15 (.split 70 (.split 78 (.split 84 (.split 3 .thin .thin) .thin) .thin) (.split 78 .thin .thin)) (.split 70 (.split 78 .thin .thin) .thin)) (.split 70 (.split 3 .thin .thin) .thin)))

private theorem p02_08 {s : Nat → Bool} (free : Free s 90)
    (hl : prefix s = 7033703) (hr : prefix (reflect s) = 7744743) : Result s winners := by
  have held := held_pair (seed := 813192255489085045993706517) hl hr (by decide) (by decide +kernel)
  exact sound p02_08Tree winners 813192255489085045993706517 0 (by decide +kernel) free held (by simp)

private def p02_09Tree : Tree := (.split 82 (.split 11 (.split 78 (.split 7 (.split 80 (.split 3 (.split 15 (.split 76 (.split 84 (.split 1 (.split 13 .thin .thin) (.split 13 .thin .thin)) .thin) (.split 70 .thin .thin)) (.split 76 (.split 84 .thin .thin) .thin)) (.split 76 (.split 84 (.split 15 .thin .thin) .thin) .thin)) (.split 3 (.split 15 (.split 13 .thin .thin) .thin) .thin)) (.split 15 (.split 74 (.split 58 (.split 86 .thin .thin) .thin) .thin) (.split 74 .thin .thin))) (.split 7 (.split 84 (.split 15 (.split 1 .thin .thin) .thin) .thin) .thin)) (.split 70 (.split 78 (.split 1 (.split 5 (.split 58 .thin .thin) .thin) (.split 58 .thin .thin)) .thin) (.split 78 .thin .thin))) (.split 11 (.split 80 (.split 15 (.split 3 (.split 7 .thin .thin) .thin) .thin) .thin) (.split 80 .thin .thin)))

private theorem p02_09 {s : Nat → Bool} (free : Free s 90)
    (hl : prefix s = 7033703) (hr : prefix (reflect s) = 7744749) : Result s winners := by
  have held := held_pair (seed := 668121157135329545028965397) hl hr (by decide) (by decide +kernel)
  exact sound p02_09Tree winners 668121157135329545028965397 0 (by decide +kernel) free held (by simp)

private def p02_10Tree : Tree := (.split 70 (.split 11 (.split 58 (.split 1 (.split 13 (.split 78 (.split 15 (.split 25 (.split 86 (.split 3 (.split 68 (.split 74 .thin .thin) (.split 74 .thin .thin)) (.split 68 (.split 74 .thin .thin) (.split 74 .thin .thin))) (.split 3 (.split 68 .thin .thin) (.split 68 .thin .thin))) (.split 86 (.split 74 .thin .thin) .thin)) (.split 25 (.split 86 (.split 68 .thin .thin) .thin) .thin)) (.split 15 (.split 25 (.split 86 .thin .thin) .thin) (.split 25 .thin .thin))) (.split 3 (.split 9 (.split 68 (.split 5 .thin .thin) .thin) (.split 82 .thin .thin)) (.split 9 .thin .thin))) (.split 13 (.split 15 (.split 78 (.split 86 (.split 74 .thin .thin) .thin) .thin) (.split 76 .thin .thin)) (.split 9 (.split 5 .thin .thin) .thin))) (.split 1 (.split 13 (.split 15 (.split 3 (.split 86 .thin .thin) .thin) .thin) (.split 3 .thin .thin)) (.split 15 (.split 13 .thin .thin) .thin))) (.split 58 (.split 1 (.split 78 (.split 5 (.split 86 (.split 68 .thin .thin) .thin) (.split 86 .thin .thin)) (.split 86 .thin .thin)) (.split 78 (.split 86 .thin .thin) .thin)) (.split 1 .thin .thin))) (.split 11 (.split 3 (.split 15 (.split 13 (.split 58 (.split 9 .thin .thin) .thin) (.split 58 .thin .thin)) (.split 58 .thin .thin)) (.split 13 (.split 15 .thin .thin) .thin)) (.split 3 .thin .thin)))

private theorem p02_10 {s : Nat → Bool} (free : Free s 90)
    (hl : prefix s = 7033703) (hr : prefix (reflect s) = 7744967) : Result s winners := by
  have held := held_pair (seed := 812597237312243470696780821) hl hr (by decide) (by decide +kernel)
  exact sound p02_10Tree winners 812597237312243470696780821 0 (by decide +kernel) free held (by simp)

private def p02_11Tree : Tree := (.split 7 (.split 3 (.split 9 (.split 86 (.split 11 (.split 70 (.split 76 (.split 15 (.split 82 (.enclosed 1142929420473210491642393655) .thin) (.split 82 .thin .thin)) (.split 15 .thin .thin)) (.split 76 (.split 15 .thin .thin) .thin)) (.split 70 (.split 82 (.split 5 .thin .thin) .thin) .thin)) (.split 11 (.split 76 (.split 1 .thin .thin) .thin) .thin)) (.split 68 (.split 1 (.split 76 (.split 86 .thin .thin) .thin) (.split 5 .thin .thin)) (.split 76 .thin .thin))) (.split 9 (.split 68 (.split 11 (.split 86 (.split 13 .thin .thin) .thin) (.split 86 .thin .thin)) (.split 11 .thin .thin)) (.split 68 (.split 13 .thin .thin) .thin))) (.split 9 (.split 86 (.split 3 (.split 5 (.split 68 .thin .thin) (.split 68 .thin .thin)) (.split 11 .thin .thin)) .thin) (.split 86 .thin .thin)))

private theorem p02_11 {s : Nat → Bool} (free : Free s 90)
    (hl : prefix s = 7033703) (hr : prefix (reflect s) = 7769799) : Result s winners := by
  have held := held_pair (seed := 812590145115607881677607957) hl hr (by decide) (by decide +kernel)
  exact sound p02_11Tree winners 812590145115607881677607957 0 (by decide +kernel) free held (by simp)

theorem left2 {s : Nat → Bool} (free : Free s 90) (hl : prefix s = 7033703)
    (membership : prefix (reflect s) ∈ prefixes) : Result s winners := by
  simp only [prefixes, List.mem_cons, List.not_mem_nil, or_false] at membership
  rcases membership with h | h | h | h | h | h | h | h | h | h | h | h
  · exact p02_00 free hl h
  · exact p02_01 free hl h
  · exact p02_02 free hl h
  · exact p02_03 free hl h
  · exact p02_04 free hl h
  · exact p02_05 free hl h
  · exact p02_06 free hl h
  · exact p02_07 free hl h
  · exact p02_08 free hl h
  · exact p02_09 free hl h
  · exact p02_10 free hl h
  · exact p02_11 free hl h

end Erdos142Interval90.Bilateral
