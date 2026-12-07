import BilateralWords

namespace Erdos142Interval90.Bilateral
open FourTermInterval Erdos142Interval90.FourteenPrefixes
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private def p11_00Tree : Tree := (.split 80 (.split 84 (.split 13 (.split 88 (.split 3 .thin .thin) .thin) .thin) .thin) (.split 84 .thin .thin))

private theorem p11_00 {s : Nat → Bool} (free : Free s 90)
    (hl : prefix s = 7769799) (hr : prefix (reflect s) = 6003255) : Result s winners := by
  have held := held_pair (seed := 815423011740227398517674005) hl hr (by decide) (by decide +kernel)
  exact sound p11_00Tree winners 815423011740227398517674005 0 (by decide +kernel) free held (by simp)

private def p11_01Tree : Tree := (.split 80 (.split 3 (.split 13 (.split 25 (.split 84 (.split 86 .thin .thin) .thin) .thin) (.split 84 .thin .thin)) (.split 13 .thin .thin)) (.split 3 .thin .thin))

private theorem p11_01 {s : Nat → Bool} (free : Free s 90)
    (hl : prefix s = 7769799) (hr : prefix (reflect s) = 6003259) : Result s winners := by
  have held := held_pair (seed := 786408792069476298324725781) hl hr (by decide) (by decide +kernel)
  exact sound p11_01Tree winners 786408792069476298324725781 0 (by decide +kernel) free held (by simp)

private def p11_02Tree : Tree := (.split 82 (.split 3 (.split 78 (.split 86 (.split 13 (.split 19 (.split 74 (.split 7 (.split 80 (.enclosed 1142068974034129880467397175) .thin) (.split 80 .thin .thin)) (.split 7 .thin .thin)) (.split 74 (.split 80 .thin .thin) .thin)) (.split 19 (.split 74 (.split 7 .thin .thin) .thin) .thin)) (.split 19 (.split 74 (.split 5 .thin .thin) .thin) (.split 74 .thin .thin))) (.split 19 (.split 86 (.split 7 (.split 11 .thin .thin) .thin) .thin) (.split 11 .thin .thin))) (.split 78 (.split 11 (.split 88 (.split 13 (.split 74 .thin .thin) .thin) .thin) (.split 19 .thin .thin)) (.split 88 .thin .thin))) (.split 3 (.split 80 (.split 11 (.split 84 (.split 7 .thin .thin) .thin) (.split 7 .thin .thin)) .thin) (.split 11 .thin .thin)))

private theorem p11_02 {s : Nat → Bool} (free : Free s 90)
    (hl : prefix s = 7769799) (hr : prefix (reflect s) = 7033703) : Result s winners := by
  have held := held_pair (seed := 813165574716423162874318869) hl hr (by decide) (by decide +kernel)
  exact sound p11_02Tree winners 813165574716423162874318869 0 (by decide +kernel) free held (by simp)

private def p11_03Tree : Tree := (.split 76 (.split 80 (.split 72 (.split 84 (.split 3 (.split 11 (.split 82 .thin .thin) (.split 82 .thin .thin)) (.split 11 .thin .thin)) (.split 3 .thin .thin)) (.split 3 (.split 84 .thin .thin) .thin)) (.split 82 (.split 1 .thin .thin) .thin)) (.split 3 (.split 80 .thin .thin) .thin))

private theorem p11_03 {s : Nat → Bool} (free : Free s 90)
    (hl : prefix s = 7769799) (hr : prefix (reflect s) = 7220461) : Result s winners := by
  have held := held_pair (seed := 668121157137019284741181461) hl hr (by decide) (by decide +kernel)
  exact sound p11_03Tree winners 668121157137019284741181461 0 (by decide +kernel) free held (by simp)

private def p11_04Tree : Tree := (.split 80 (.split 84 (.split 17 (.split 82 (.split 1 (.split 3 (.split 11 .thin .thin) (.split 11 .thin .thin)) (.split 11 .thin .thin)) (.split 3 .thin .thin)) (.split 82 (.split 1 .thin .thin) .thin)) (.split 82 (.split 11 .thin .thin) .thin)) (.split 3 (.split 86 (.split 1 .thin .thin) .thin) .thin))

private theorem p11_04 {s : Nat → Bool} (free : Free s 90)
    (hl : prefix s = 7769799) (hr : prefix (reflect s) = 7452855) : Result s winners := by
  have held := held_pair (seed := 815458438674081098367258645) hl hr (by decide) (by decide +kernel)
  exact sound p11_04Tree winners 815458438674081098367258645 0 (by decide +kernel) free held (by simp)

private def p11_05Tree : Tree := (.split 88 (.split 11 (.split 84 (.split 82 (.split 3 (.split 7 (.split 76 .thin .thin) (.split 76 .thin .thin)) (.split 7 .thin .thin)) (.split 3 .thin .thin)) (.split 82 .thin .thin)) (.split 3 (.split 84 .thin .thin) .thin)) (.split 11 (.split 84 .thin .thin) .thin))

private theorem p11_05 {s : Nat → Bool} (free : Free s 90)
    (hl : prefix s = 7769799) (hr : prefix (reflect s) = 7461431) : Result s winners := by
  have held := held_pair (seed := 815423014007930548387074069) hl hr (by decide) (by decide +kernel)
  exact sound p11_05Tree winners 815423014007930548387074069 0 (by decide +kernel) free held (by simp)

private def p11_06Tree : Tree := (.split 80 (.split 17 (.split 3 (.split 76 (.split 88 (.split 11 (.split 74 .thin .thin) .thin) .thin) (.split 86 .thin .thin)) (.split 76 (.split 88 .thin .thin) .thin)) (.split 3 (.split 76 .thin .thin) .thin)) (.split 3 (.split 7 .thin .thin) .thin))

private theorem p11_06 {s : Nat → Bool} (free : Free s 90)
    (hl : prefix s = 7769799) (hr : prefix (reflect s) = 7562603) : Result s winners := by
  have held := held_pair (seed := 784149556486436026139824149) hl hr (by decide) (by decide +kernel)
  exact sound p11_06Tree winners 784149556486436026139824149 0 (by decide +kernel) free held (by simp)

private def p11_07Tree : Tree := (.split 80 (.split 84 (.split 13 (.split 88 (.split 3 (.split 17 .thin .thin) .thin) .thin) (.split 1 .thin .thin)) (.split 13 .thin .thin)) (.split 84 (.split 1 .thin .thin) .thin))

private theorem p11_07 {s : Nat → Bool} (free : Free s 90)
    (hl : prefix s = 7769799) (hr : prefix (reflect s) = 7576119) : Result s winners := by
  have held := held_pair (seed := 815423011738116336192344085) hl hr (by decide) (by decide +kernel)
  exact sound p11_07Tree winners 815423011738116336192344085 0 (by decide +kernel) free held (by simp)

private def p11_08Tree : Tree := (.split 76 (.split 17 (.split 3 (.split 72 (.split 80 (.split 84 (.split 88 (.split 11 .thin .thin) .thin) (.split 11 .thin .thin)) (.split 84 (.split 88 .thin .thin) .thin)) (.split 84 (.split 5 (.split 11 .thin .thin) (.split 11 .thin .thin)) (.split 5 .thin .thin))) (.split 72 (.split 84 (.split 88 (.split 11 .thin .thin) .thin) (.split 11 .thin .thin)) (.split 84 (.split 11 .thin .thin) .thin))) (.split 3 (.split 72 (.split 80 .thin .thin) .thin) (.split 72 .thin .thin))) (.split 86 (.split 3 (.split 5 .thin .thin) .thin) .thin))

private theorem p11_08 {s : Nat → Bool} (free : Free s 90)
    (hl : prefix s = 7769799) (hr : prefix (reflect s) = 7744743) : Result s winners := by
  have held := held_pair (seed := 813192255489085935845658645) hl hr (by decide) (by decide +kernel)
  exact sound p11_08Tree winners 813192255489085935845658645 0 (by decide +kernel) free held (by simp)

private def p11_09Tree : Tree := (.split 76 (.split 17 (.split 80 (.split 82 (.split 3 (.split 11 (.split 84 (.split 72 (.split 1 .thin (.split 5 .thin (.split 9 .thin .thin))) (.split 1 .thin (.split 5 .thin (.split 9 .thin .thin)))) (.split 72 .thin .thin)) (.split 84 (.split 72 .thin .thin) .thin)) (.split 11 (.split 84 (.split 72 .thin .thin) .thin) (.split 84 .thin .thin))) (.split 3 (.split 11 .thin .thin) .thin)) (.split 82 (.split 11 (.split 1 .thin .thin) .thin) .thin)) (.split 82 (.split 3 (.split 78 (.split 5 .thin .thin) .thin) (.split 78 .thin .thin)) .thin)) (.split 86 (.split 3 (.split 11 (.split 5 .thin .thin) .thin) (.split 11 .thin .thin)) (.split 3 .thin .thin)))

private theorem p11_09 {s : Nat → Bool} (free : Free s 90)
    (hl : prefix s = 7769799) (hr : prefix (reflect s) = 7744749) : Result s winners := by
  have held := held_pair (seed := 668121157135330434880917525) hl hr (by decide) (by decide +kernel)
  exact sound p11_09Tree winners 668121157135330434880917525 0 (by decide +kernel) free held (by simp)

private def p11_10Tree : Tree := (.split 17 (.split 76 (.split 72 (.split 3 (.split 86 (.split 5 (.split 11 (.split 1 .thin (.split 7 .thin (.split 9 .thin (.split 13 .thin (.split 74 .thin (.split 78 .thin (.split 80 .thin (.split 82 .thin .thin)))))))) (.split 1 .thin (.split 7 .thin (.split 9 .thin (.split 74 .thin (.split 78 .thin (.split 80 .thin (.split 82 .thin .thin)))))))) (.split 11 (.split 1 .thin (.split 9 .thin .thin)) (.split 7 .thin .thin))) (.split 5 (.split 11 .thin .thin) (.split 11 .thin .thin))) (.split 86 (.split 11 (.split 7 .thin (.split 9 .thin (.split 13 .thin (.split 74 .thin (.split 78 .thin (.split 80 .thin (.split 82 .thin .thin))))))) (.split 7 .thin (.split 9 .thin (.split 74 .thin (.split 78 .thin (.split 80 .thin (.split 82 .thin .thin))))))) (.split 11 .thin .thin))) (.split 3 (.split 86 (.split 5 .thin .thin) .thin) (.split 86 .thin .thin))) (.split 3 (.split 86 (.split 5 .thin .thin) .thin) (.split 86 .thin .thin))) (.split 3 (.split 72 (.split 76 (.split 5 .thin .thin) .thin) (.split 5 .thin .thin)) (.split 72 (.split 76 .thin .thin) .thin)))

private theorem p11_10 {s : Nat → Bool} (free : Free s 90)
    (hl : prefix s = 7769799) (hr : prefix (reflect s) = 7744967) : Result s winners := by
  have held := held_pair (seed := 812597237312244360548732949) hl hr (by decide) (by decide +kernel)
  exact sound p11_10Tree winners 812597237312244360548732949 0 (by decide +kernel) free held (by simp)

private def p11_11Tree : Tree := (.split 13 (.split 1 (.split 5 (.split 7 (.split 72 (.split 84 (.split 11 .thin .thin) .thin) (.split 84 .thin .thin)) (.split 72 (.split 84 .thin .thin) .thin)) (.split 7 (.split 72 (.split 84 .thin .thin) .thin) (.split 9 .thin .thin))) (.split 7 (.split 72 (.split 84 (.split 5 .thin .thin) .thin) (.split 84 .thin .thin)) (.split 72 (.split 84 .thin .thin) .thin))) (.split 1 (.split 5 (.split 84 (.split 7 .thin .thin) .thin) (.split 9 .thin .thin)) (.split 5 (.split 84 .thin .thin) .thin)))

private theorem p11_11 {s : Nat → Bool} (free : Free s 90)
    (hl : prefix s = 7769799) (hr : prefix (reflect s) = 7769799) : Result s winners := by
  have held := held_pair (seed := 812590145115608771529560085) hl hr (by decide) (by decide +kernel)
  exact sound p11_11Tree winners 812590145115608771529560085 0 (by decide +kernel) free held (by simp)

theorem left11 {s : Nat → Bool} (free : Free s 90) (hl : prefix s = 7769799)
    (membership : prefix (reflect s) ∈ prefixes) : Result s winners := by
  simp only [prefixes, List.mem_cons, List.not_mem_nil, or_false] at membership
  rcases membership with h | h | h | h | h | h | h | h | h | h | h | h
  · exact p11_00 free hl h
  · exact p11_01 free hl h
  · exact p11_02 free hl h
  · exact p11_03 free hl h
  · exact p11_04 free hl h
  · exact p11_05 free hl h
  · exact p11_06 free hl h
  · exact p11_07 free hl h
  · exact p11_08 free hl h
  · exact p11_09 free hl h
  · exact p11_10 free hl h
  · exact p11_11 free hl h

end Erdos142Interval90.Bilateral
