import BilateralWords

namespace Erdos142Interval90.Bilateral
open FourTermInterval Erdos142Interval90.FourteenPrefixes
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private def p06_00Tree : Tree := (.split 9 (.split 76 (.split 82 (.split 11 (.split 86 (.split 15 (.split 78 .thin .thin) .thin) .thin) (.split 86 .thin .thin)) (.split 5 .thin .thin)) (.split 78 .thin .thin)) (.split 76 (.split 82 .thin .thin) .thin))

private theorem p06_00 {s : Nat → Bool} (free : Free s 90)
    (hl : prefix s = 7562603) (hr : prefix (reflect s) = 6003255) : Result s winners := by
  have held := held_pair (seed := 815423011740227333350560837) hl hr (by decide) (by decide +kernel)
  exact sound p06_00Tree winners 815423011740227333350560837 0 (by decide +kernel) free held (by simp)

private def p06_01Tree : Tree := (.split 9 (.split 31 (.split 1 (.split 80 (.split 13 (.split 86 (.split 82 .thin .thin) .thin) .thin) .thin) (.split 86 .thin .thin)) (.split 80 .thin .thin)) (.split 86 .thin .thin))

private theorem p06_01 {s : Nat → Bool} (free : Free s 90)
    (hl : prefix s = 7562603) (hr : prefix (reflect s) = 6003259) : Result s winners := by
  have held := held_pair (seed := 786408792069476233157612613) hl hr (by decide) (by decide +kernel)
  exact sound p06_01Tree winners 786408792069476233157612613 0 (by decide +kernel) free held (by simp)

private def p06_02Tree : Tree := (.split 11 (.split 7 (.split 9 (.split 64 (.split 76 (.split 74 (.split 1 (.split 86 (.split 5 (.split 21 .thin .thin) (.split 21 .thin .thin)) (.split 5 .thin .thin)) (.split 86 (.split 5 .thin .thin) .thin)) (.split 1 (.split 88 .thin .thin) .thin)) (.split 74 (.split 86 .thin .thin) .thin)) (.split 74 (.split 1 (.split 5 .thin .thin) .thin) .thin)) (.split 82 (.split 74 (.split 86 (.split 76 .thin .thin) .thin) .thin) .thin)) (.split 9 (.split 74 (.split 1 (.split 78 .thin .thin) .thin) .thin) (.split 74 .thin .thin))) (.split 64 (.split 82 (.split 5 (.split 84 .thin .thin) .thin) .thin) .thin))

private theorem p06_02 {s : Nat → Bool} (free : Free s 90)
    (hl : prefix s = 7562603) (hr : prefix (reflect s) = 7033703) : Result s winners := by
  have held := held_pair (seed := 813165574716423097707205701) hl hr (by decide) (by decide +kernel)
  exact sound p06_02Tree winners 813165574716423097707205701 0 (by decide +kernel) free held (by simp)

private def p06_03Tree : Tree := (.split 1 (.split 9 (.split 74 (.split 13 (.split 78 (.split 82 (.split 15 (.split 27 (.split 86 .thin .thin) .thin) (.split 27 .thin .thin)) .thin) (.split 82 .thin .thin)) (.split 72 (.split 78 .thin .thin) .thin)) (.split 27 (.split 72 .thin .thin) .thin)) (.split 74 (.split 82 (.split 13 .thin .thin) .thin) .thin)) (.split 15 (.split 74 (.split 78 (.split 86 .thin .thin) .thin) .thin) (.split 80 .thin .thin)))

private theorem p06_03 {s : Nat → Bool} (free : Free s 90)
    (hl : prefix s = 7562603) (hr : prefix (reflect s) = 7220461) : Result s winners := by
  have held := held_pair (seed := 668121157137019219574068293) hl hr (by decide) (by decide +kernel)
  exact sound p06_03Tree winners 668121157137019219574068293 0 (by decide +kernel) free held (by simp)

private def p06_04Tree : Tree := (.split 11 (.split 82 (.split 3 (.split 84 (.split 5 (.split 7 (.split 80 (.split 1 .thin .thin) .thin) (.split 1 .thin .thin)) (.split 7 (.split 80 .thin .thin) .thin)) (.split 7 (.split 1 .thin .thin) .thin)) (.split 86 (.split 7 (.split 78 .thin .thin) .thin) .thin)) (.split 3 (.split 84 (.split 5 .thin .thin) .thin) .thin)) (.split 82 (.split 86 (.split 5 .thin .thin) .thin) .thin))

private theorem p06_04 {s : Nat → Bool} (free : Free s 90)
    (hl : prefix s = 7562603) (hr : prefix (reflect s) = 7452855) : Result s winners := by
  have held := held_pair (seed := 815458438674081033200145477) hl hr (by decide) (by decide +kernel)
  exact sound p06_04Tree winners 815458438674081033200145477 0 (by decide +kernel) free held (by simp)

private def p06_05Tree : Tree := (.split 11 (.split 7 (.split 86 (.split 3 (.split 82 (.split 9 (.split 29 (.split 78 .thin .thin) .thin) (.split 29 .thin .thin)) (.split 9 .thin .thin)) (.split 82 (.split 78 .thin .thin) .thin)) (.split 3 (.split 29 .thin .thin) .thin)) (.split 3 (.split 84 (.split 5 .thin .thin) .thin) .thin)) (.split 86 (.split 7 (.split 82 .thin .thin) .thin) .thin))

private theorem p06_05 {s : Nat → Bool} (free : Free s 90)
    (hl : prefix s = 7562603) (hr : prefix (reflect s) = 7461431) : Result s winners := by
  have held := held_pair (seed := 815423014007930483219960901) hl hr (by decide) (by decide +kernel)
  exact sound p06_05Tree winners 815423014007930483219960901 0 (by decide +kernel) free held (by simp)

private def p06_06Tree : Tree := (.split 9 (.split 80 (.split 1 (.split 7 (.split 76 (.split 88 (.split 5 .thin .thin) .thin) .thin) (.split 5 .thin .thin)) (.split 88 (.split 13 .thin .thin) .thin)) (.split 7 (.split 1 .thin .thin) .thin)) (.split 7 (.split 74 (.split 76 .thin .thin) .thin) .thin))

private theorem p06_06 {s : Nat → Bool} (free : Free s 90)
    (hl : prefix s = 7562603) (hr : prefix (reflect s) = 7562603) : Result s winners := by
  have held := held_pair (seed := 784149556486435960972710981) hl hr (by decide) (by decide +kernel)
  exact sound p06_06Tree winners 784149556486435960972710981 0 (by decide +kernel) free held (by simp)

private def p06_07Tree : Tree := (.split 9 (.split 82 (.split 86 (.split 11 (.split 13 (.split 78 .thin .thin) .thin) .thin) .thin) .thin) (.split 82 .thin .thin))

private theorem p06_07 {s : Nat → Bool} (free : Free s 90)
    (hl : prefix s = 7562603) (hr : prefix (reflect s) = 7576119) : Result s winners := by
  have held := held_pair (seed := 815423011738116271025230917) hl hr (by decide) (by decide +kernel)
  exact sound p06_07Tree winners 815423011738116271025230917 0 (by decide +kernel) free held (by simp)

private def p06_08Tree : Tree := (.split 78 (.split 11 (.split 82 (.split 3 (.split 15 (.split 13 (.split 74 (.split 86 .thin .thin) .thin) (.split 84 .thin .thin)) (.split 13 .thin .thin)) (.split 13 (.split 74 .thin .thin) .thin)) (.split 9 (.split 84 .thin .thin) .thin)) (.split 72 (.split 82 (.split 86 .thin .thin) .thin) .thin)) (.split 11 (.split 82 (.split 84 .thin .thin) .thin) .thin))

private theorem p06_08 {s : Nat → Bool} (free : Free s 90)
    (hl : prefix s = 7562603) (hr : prefix (reflect s) = 7744743) : Result s winners := by
  have held := held_pair (seed := 813192255489085870678545477) hl hr (by decide) (by decide +kernel)
  exact sound p06_08Tree winners 813192255489085870678545477 0 (by decide +kernel) free held (by simp)

private def p06_09Tree : Tree := (.split 9 (.split 82 (.split 13 (.split 74 (.split 78 (.split 1 (.split 15 (.split 86 (.split 3 .thin .thin) .thin) (.split 86 .thin .thin)) (.split 15 .thin .thin)) (.split 1 .thin .thin)) (.split 3 (.split 15 .thin .thin) .thin)) (.split 3 (.split 80 (.split 15 .thin .thin) .thin) .thin)) (.split 13 (.split 80 (.split 3 .thin .thin) .thin) .thin)) (.split 82 (.split 74 (.split 13 (.split 86 .thin .thin) .thin) .thin) .thin))

private theorem p06_09 {s : Nat → Bool} (free : Free s 90)
    (hl : prefix s = 7562603) (hr : prefix (reflect s) = 7744749) : Result s winners := by
  have held := held_pair (seed := 668121157135330369713804357) hl hr (by decide) (by decide +kernel)
  exact sound p06_09Tree winners 668121157135330369713804357 0 (by decide +kernel) free held (by simp)

private def p06_10Tree : Tree := (.split 72 (.split 9 (.split 1 (.split 13 (.split 74 (.split 78 (.split 86 (.split 5 .thin .thin) .thin) (.split 86 .thin .thin)) (.split 86 (.split 3 .thin .thin) .thin)) (.split 86 (.split 3 .thin .thin) .thin)) (.split 76 (.split 86 (.split 5 .thin .thin) .thin) .thin)) (.split 13 (.split 86 (.split 1 .thin .thin) .thin) (.split 1 .thin .thin))) (.split 11 (.split 13 (.split 86 .thin .thin) .thin) .thin))

private theorem p06_10 {s : Nat → Bool} (free : Free s 90)
    (hl : prefix s = 7562603) (hr : prefix (reflect s) = 7744967) : Result s winners := by
  have held := held_pair (seed := 812597237312244295381619781) hl hr (by decide) (by decide +kernel)
  exact sound p06_10Tree winners 812597237312244295381619781 0 (by decide +kernel) free held (by simp)

private def p06_11Tree : Tree := (.split 9 (.split 72 (.split 1 (.split 13 (.split 86 (.split 78 (.split 5 .thin .thin) .thin) .thin) (.split 86 .thin .thin)) (.split 86 (.split 13 .thin .thin) .thin)) (.split 13 (.split 86 .thin .thin) .thin)) (.split 13 (.split 82 .thin .thin) .thin))

private theorem p06_11 {s : Nat → Bool} (free : Free s 90)
    (hl : prefix s = 7562603) (hr : prefix (reflect s) = 7769799) : Result s winners := by
  have held := held_pair (seed := 812590145115608706362446917) hl hr (by decide) (by decide +kernel)
  exact sound p06_11Tree winners 812590145115608706362446917 0 (by decide +kernel) free held (by simp)

theorem left6 {s : Nat → Bool} (free : Free s 90) (hl : prefix s = 7562603)
    (membership : prefix (reflect s) ∈ prefixes) : Result s winners := by
  simp only [prefixes, List.mem_cons, List.not_mem_nil, or_false] at membership
  rcases membership with h | h | h | h | h | h | h | h | h | h | h | h
  · exact p06_00 free hl h
  · exact p06_01 free hl h
  · exact p06_02 free hl h
  · exact p06_03 free hl h
  · exact p06_04 free hl h
  · exact p06_05 free hl h
  · exact p06_06 free hl h
  · exact p06_07 free hl h
  · exact p06_08 free hl h
  · exact p06_09 free hl h
  · exact p06_10 free hl h
  · exact p06_11 free hl h

end Erdos142Interval90.Bilateral
