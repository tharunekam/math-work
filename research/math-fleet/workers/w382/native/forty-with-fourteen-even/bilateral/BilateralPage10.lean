import BilateralWords

namespace Erdos142Interval90.Bilateral
open FourTermInterval Erdos142Interval90.FourteenPrefixes
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private def p10_00Tree : Tree := (.split 13 (.split 76 (.split 78 (.split 3 (.split 80 (.split 84 .thin .thin) .thin) (.split 80 .thin .thin)) (.split 3 .thin .thin)) (.split 78 (.split 3 .thin .thin) .thin)) (.split 84 (.split 3 .thin .thin) .thin))

private theorem p10_00 {s : Nat → Bool} (free : Free s 90)
    (hl : prefix s = 7744967) (hr : prefix (reflect s) = 6003255) : Result s winners := by
  have held := held_pair (seed := 815423011740227397510844437) hl hr (by decide) (by decide +kernel)
  exact sound p10_00Tree winners 815423011740227397510844437 0 (by decide +kernel) free held (by simp)

private def p10_01Tree : Tree := (.split 13 (.split 25 (.split 80 (.split 84 (.split 1 (.split 86 (.split 3 .thin .thin) .thin) (.split 15 .thin .thin)) (.split 1 .thin .thin)) (.split 1 .thin .thin)) (.split 80 (.split 84 .thin .thin) .thin)) (.split 3 (.split 25 (.split 78 .thin .thin) .thin) .thin))

private theorem p10_01 {s : Nat → Bool} (free : Free s 90)
    (hl : prefix s = 7744967) (hr : prefix (reflect s) = 6003259) : Result s winners := by
  have held := held_pair (seed := 786408792069476297317896213) hl hr (by decide) (by decide +kernel)
  exact sound p10_01Tree winners 786408792069476297317896213 0 (by decide +kernel) free held (by simp)

private def p10_02Tree : Tree := (.split 19 (.split 11 (.split 64 (.split 76 (.split 31 (.split 74 (.split 78 (.split 88 (.split 3 (.split 7 (.split 13 (.split 84 .thin .thin) (.split 84 .thin .thin)) (.split 13 (.split 84 .thin .thin) (.split 84 .thin .thin))) (.split 7 (.split 13 .thin .thin) (.split 13 .thin .thin))) (.split 3 (.split 13 .thin .thin) .thin)) (.split 88 (.split 3 (.split 7 .thin .thin) .thin) .thin)) (.split 88 (.split 3 (.split 15 (.split 7 .thin .thin) .thin) (.split 15 .thin .thin)) (.split 3 .thin .thin))) (.split 74 (.split 78 (.split 3 (.split 86 .thin .thin) .thin) .thin) (.split 3 .thin .thin))) (.split 7 (.split 31 (.split 74 (.split 86 .thin .thin) .thin) (.split 74 .thin .thin)) (.split 74 .thin .thin))) (.split 13 (.split 74 (.split 1 (.split 31 (.split 3 .thin .thin) .thin) (.split 31 .thin .thin)) (.split 1 .thin .thin)) (.split 74 (.split 3 .thin .thin) .thin))) (.split 64 (.split 76 (.split 3 (.split 56 (.split 88 (.split 15 .thin .thin) .thin) (.split 88 .thin .thin)) (.split 7 (.split 56 .thin .thin) .thin)) (.split 3 .thin .thin)) (.split 1 (.split 56 .thin .thin) .thin))) (.split 78 (.split 11 (.split 74 (.split 1 (.split 7 (.split 86 .thin .thin) .thin) (.split 7 .thin .thin)) (.split 1 .thin .thin)) (.split 1 (.split 7 .thin .thin) .thin)) (.split 11 .thin .thin)))

private theorem p10_02 {s : Nat → Bool} (free : Free s 90)
    (hl : prefix s = 7744967) (hr : prefix (reflect s) = 7033703) : Result s winners := by
  have held := held_pair (seed := 813165574716423161867489301) hl hr (by decide) (by decide +kernel)
  exact sound p10_02Tree winners 813165574716423161867489301 0 (by decide +kernel) free held (by simp)

private def p10_03Tree : Tree := (.split 76 (.split 72 (.split 80 (.split 84 (.split 3 (.split 13 (.split 82 (.split 1 .thin (.split 5 .thin (.split 7 .thin (.split 9 .thin .thin)))) (.split 1 .thin (.split 5 .thin (.split 7 .thin (.split 9 .thin .thin))))) (.split 82 .thin .thin)) (.split 13 (.split 82 .thin .thin) .thin)) (.split 3 (.split 13 .thin .thin) .thin)) (.split 3 (.split 13 (.split 82 .thin .thin) .thin) (.split 13 .thin .thin))) (.split 3 (.split 74 (.split 86 (.split 11 .thin .thin) .thin) (.split 11 .thin .thin)) (.split 74 (.split 86 .thin .thin) .thin))) (.split 86 (.split 3 (.split 15 .thin .thin) (.split 15 .thin .thin)) (.split 3 .thin .thin)))

private theorem p10_03 {s : Nat → Bool} (free : Free s 90)
    (hl : prefix s = 7744967) (hr : prefix (reflect s) = 7220461) : Result s winners := by
  have held := held_pair (seed := 668121157137019283734351893) hl hr (by decide) (by decide +kernel)
  exact sound p10_03Tree winners 668121157137019283734351893 0 (by decide +kernel) free held (by simp)

private def p10_04Tree : Tree := (.split 17 (.split 13 (.split 80 (.split 84 (.split 3 (.split 82 (.split 15 (.split 86 (.split 1 .thin (.split 5 .thin (.split 7 .thin (.split 9 .thin .thin)))) (.split 1 .thin (.split 5 .thin (.split 7 .thin (.split 9 .thin .thin))))) (.split 86 (.split 1 .thin (.split 5 .thin (.split 7 .thin (.split 9 .thin .thin)))) (.split 1 .thin (.split 5 .thin (.split 7 .thin (.split 9 .thin .thin)))))) (.split 15 (.split 1 .thin (.split 5 .thin (.split 7 .thin (.split 9 .thin .thin)))) (.split 1 .thin (.split 5 .thin (.split 7 .thin (.split 9 .thin .thin)))))) (.split 82 (.split 15 (.split 86 .thin .thin) (.split 7 .thin .thin)) (.split 15 .thin .thin))) (.split 3 (.split 82 (.enclosed 1144363000064606898975004855) .thin) (.split 82 .thin .thin))) (.split 3 (.split 84 (.split 86 .thin .thin) .thin) (.split 84 .thin .thin))) (.split 84 (.split 3 (.split 80 (.split 86 .thin .thin) .thin) (.split 80 .thin .thin)) (.split 3 .thin .thin))) (.split 82 (.split 3 (.split 78 (.split 9 .thin .thin) .thin) (.split 78 .thin .thin)) .thin))

private theorem p10_04 {s : Nat → Bool} (free : Free s 90)
    (hl : prefix s = 7744967) (hr : prefix (reflect s) = 7452855) : Result s winners := by
  have held := held_pair (seed := 815458438674081097360429077) hl hr (by decide) (by decide +kernel)
  exact sound p10_04Tree winners 815458438674081097360429077 0 (by decide +kernel) free held (by simp)

private def p10_05Tree : Tree := (.split 11 (.split 82 (.split 15 (.split 84 (.split 88 (.split 3 (.split 7 (.split 76 .thin .thin) (.split 76 .thin .thin)) (.split 7 .thin .thin)) (.split 3 .thin .thin)) (.split 3 (.split 7 .thin .thin) .thin)) (.split 86 (.split 3 (.split 88 .thin .thin) .thin) .thin)) (.split 84 (.split 3 (.split 15 .thin .thin) .thin) .thin)) (.split 88 (.split 3 (.split 78 (.split 9 .thin .thin) .thin) (.split 15 .thin .thin)) (.split 3 .thin .thin)))

private theorem p10_05 {s : Nat → Bool} (free : Free s 90)
    (hl : prefix s = 7744967) (hr : prefix (reflect s) = 7461431) : Result s winners := by
  have held := held_pair (seed := 815423014007930547380244501) hl hr (by decide) (by decide +kernel)
  exact sound p10_05Tree winners 815423014007930547380244501 0 (by decide +kernel) free held (by simp)

private def p10_06Tree : Tree := (.split 17 (.split 78 (.split 11 (.split 3 (.split 13 (.split 74 (.split 86 (.split 7 .thin .thin) .thin) (.split 88 .thin .thin)) (.split 74 (.split 86 .thin .thin) .thin)) (.split 13 (.split 74 (.split 86 .thin .thin) .thin) (.split 74 .thin .thin))) (.split 3 (.split 7 (.split 74 .thin .thin) (.split 5 .thin .thin)) (.split 7 .thin .thin))) (.split 3 (.split 11 (.split 74 .thin .thin) .thin) (.split 11 .thin .thin))) (.split 76 (.split 3 (.split 78 .thin .thin) .thin) .thin))

private theorem p10_06 {s : Nat → Bool} (free : Free s 90)
    (hl : prefix s = 7744967) (hr : prefix (reflect s) = 7562603) : Result s winners := by
  have held := held_pair (seed := 784149556486436025132994581) hl hr (by decide) (by decide +kernel)
  exact sound p10_06Tree winners 784149556486436025132994581 0 (by decide +kernel) free held (by simp)

private def p10_07Tree : Tree := (.split 13 (.split 17 (.split 78 (.split 82 (.split 86 (.split 3 (.split 9 .thin .thin) .thin) .thin) (.split 3 .thin .thin)) (.split 3 (.split 76 .thin .thin) .thin)) (.split 82 (.split 84 (.split 3 .thin .thin) .thin) .thin)) (.split 84 (.split 3 (.split 7 .thin .thin) .thin) .thin))

private theorem p10_07 {s : Nat → Bool} (free : Free s 90)
    (hl : prefix s = 7744967) (hr : prefix (reflect s) = 7576119) : Result s winners := by
  have held := held_pair (seed := 815423011738116335185514517) hl hr (by decide) (by decide +kernel)
  exact sound p10_07Tree winners 815423011738116335185514517 0 (by decide +kernel) free held (by simp)

private def p10_08Tree : Tree := (.split 17 (.split 72 (.split 76 (.split 3 (.split 13 (.split 84 (.split 88 (.split 78 (.split 1 .thin (.split 5 .thin (.split 7 .thin (.split 9 .thin .thin)))) (.split 1 .thin (.split 5 .thin (.split 7 .thin (.split 9 .thin .thin))))) (.split 78 .thin .thin)) (.split 78 (.split 82 .thin .thin) (.split 82 .thin .thin))) (.split 84 (.split 88 (.split 78 .thin .thin) .thin) (.split 78 .thin .thin))) (.split 13 (.split 84 (.split 88 (.split 78 .thin .thin) .thin) (.split 78 .thin .thin)) (.split 84 (.split 88 .thin .thin) .thin))) (.split 3 (.split 86 (.split 1 .thin (.split 5 .thin (.split 7 .thin (.split 9 .thin .thin)))) .thin) (.split 86 .thin .thin))) (.split 13 (.split 74 (.split 86 (.split 1 .thin (.split 5 .thin (.split 7 .thin (.split 9 .thin .thin)))) .thin) (.split 86 .thin .thin)) (.split 84 (.split 86 .thin .thin) .thin))) (.split 3 (.split 76 (.split 72 (.split 78 .thin .thin) .thin) .thin) (.split 76 .thin .thin)))

private theorem p10_08 {s : Nat → Bool} (free : Free s 90)
    (hl : prefix s = 7744967) (hr : prefix (reflect s) = 7744743) : Result s winners := by
  have held := held_pair (seed := 813192255489085934838829077) hl hr (by decide) (by decide +kernel)
  exact sound p10_08Tree winners 813192255489085934838829077 0 (by decide +kernel) free held (by simp)

private def p10_09Tree : Tree := (.split 17 (.split 72 (.split 76 (.split 80 (.split 84 (.split 3 (.split 13 (.split 82 (.split 1 .thin (.split 5 .thin (.split 7 .thin (.split 9 .thin .thin)))) (.split 1 .thin (.split 5 .thin (.split 7 .thin (.split 9 .thin .thin))))) (.split 82 .thin .thin)) (.split 13 (.split 82 .thin .thin) .thin)) (.split 3 (.split 13 .thin .thin) .thin)) (.split 3 (.split 13 (.split 82 .thin .thin) .thin) (.split 13 .thin .thin))) (.split 3 (.split 86 (.split 1 .thin (.split 5 .thin (.split 7 .thin (.split 9 .thin .thin)))) .thin) (.split 86 .thin .thin))) (.split 74 (.split 13 (.split 86 (.split 1 .thin (.split 5 .thin (.split 7 .thin (.split 9 .thin .thin)))) .thin) (.split 86 .thin .thin)) (.split 11 .thin .thin))) (.split 82 (.split 3 (.split 78 (.split 13 .thin .thin) .thin) .thin) .thin))

private theorem p10_09 {s : Nat → Bool} (free : Free s 90)
    (hl : prefix s = 7744967) (hr : prefix (reflect s) = 7744749) : Result s winners := by
  have held := held_pair (seed := 668121157135330433874087957) hl hr (by decide) (by decide +kernel)
  exact sound p10_09Tree winners 668121157135330433874087957 0 (by decide +kernel) free held (by simp)

private def p10_10Tree : Tree := (.split 17 (.split 72 (.split 13 (.split 3 (.split 76 (.split 86 (.split 1 (.split 5 (.split 7 .thin (.split 9 .thin (.split 11 .thin (.split 15 .thin (.split 74 .thin (.split 78 .thin (.split 80 .thin (.split 82 .thin .thin)))))))) (.split 7 (.split 9 .thin (.split 11 .thin (.split 15 .thin (.split 74 .thin (.split 78 .thin (.split 80 .thin (.split 82 .thin .thin))))))) (.split 9 (.split 11 .thin (.split 15 .thin (.split 74 .thin (.split 78 .thin (.split 80 .thin (.split 82 .thin .thin)))))) (.split 15 .thin (.split 74 .thin (.split 78 .thin (.split 80 .thin (.split 82 .thin .thin)))))))) (.split 5 (.split 7 (.split 9 .thin (.split 11 .thin (.split 15 .thin (.split 74 .thin (.split 78 .thin (.split 80 .thin (.split 82 .thin .thin))))))) (.split 9 (.split 11 .thin (.split 15 .thin (.split 74 .thin (.split 78 .thin (.split 80 .thin (.split 82 .thin .thin)))))) (.split 11 (.split 15 .thin (.split 74 .thin (.split 78 .thin (.split 80 .thin (.split 82 .thin .thin))))) (.split 15 (.split 74 .thin (.split 78 .thin (.split 80 .thin (.split 82 .thin .thin)))) (.split 74 (.split 78 .thin (.split 80 .thin (.split 82 .thin .thin))) (.split 78 (.enclosed 1147488578811428119516404375) (.split 80 (.enclosed 1146581884446717147635374743) (.split 82 (.enclosed 1142955106987873260111256215) (.enclosed 1128447997152497710014782103))))))))) (.split 7 (.split 9 (.split 11 .thin (.split 15 .thin (.split 74 .thin (.split 78 .thin (.split 80 .thin (.split 82 .thin .thin)))))) (.split 11 (.split 15 .thin (.split 74 .thin (.split 78 .thin (.split 80 .thin (.split 82 .thin .thin))))) (.split 15 (.split 74 .thin (.split 78 .thin (.split 80 .thin (.split 82 .thin .thin)))) (.split 74 (.split 78 .thin (.split 80 .thin (.split 82 .thin .thin))) (.split 78 (.enclosed 1147488578811428119516404279) (.split 80 (.enclosed 1146581884446717147635374647) (.split 82 (.enclosed 1142955106987873260111256119) (.enclosed 1128447997152497710014782007)))))))) (.split 9 (.split 11 (.split 15 .thin (.split 74 .thin (.split 78 .thin (.split 80 .thin (.split 82 .thin .thin))))) (.split 15 (.split 74 .thin (.split 78 .thin (.split 80 .thin (.split 82 .thin .thin)))) (.split 74 (.split 78 .thin (.split 80 .thin (.split 82 .thin .thin))) (.split 78 (.enclosed 1147488578811428119516403895) (.split 80 (.enclosed 1146581884446717147635374263) (.split 82 (.enclosed 1142955106987873260111255735) (.enclosed 1128447997152497710014781623))))))) (.split 15 (.split 74 .thin (.split 78 .thin (.split 80 .thin (.split 82 .thin .thin)))) (.split 74 (.split 78 .thin (.split 80 .thin (.split 82 .thin .thin))) (.split 78 (.enclosed 1147488578811428119516402359) (.split 80 (.enclosed 1146581884446717147635372727) (.split 82 (.enclosed 1142955106987873260111254199) (.enclosed 1128447997152497710014780087)))))))))) (.split 1 (.split 5 .thin (.split 7 .thin (.split 9 .thin .thin))) (.split 5 (.split 7 .thin (.split 9 .thin (.split 11 .thin (.split 15 .thin (.split 74 .thin (.split 78 .thin .thin)))))) (.split 7 (.split 9 .thin (.split 11 .thin (.split 15 .thin (.split 74 .thin (.split 78 .thin .thin))))) (.split 9 (.split 11 .thin (.split 15 .thin (.split 74 .thin (.split 78 .thin .thin)))) (.split 15 .thin (.split 74 .thin (.split 78 .thin .thin)))))))) (.split 86 (.split 1 (.split 5 .thin (.split 7 .thin (.split 9 .thin .thin))) (.split 5 (.split 7 .thin (.split 9 .thin (.split 11 .thin (.split 15 .thin (.split 80 .thin (.split 84 .thin .thin)))))) (.split 7 (.split 9 .thin (.split 11 .thin (.split 15 .thin (.split 80 .thin (.split 84 .thin .thin))))) (.split 9 (.split 11 .thin (.split 15 .thin (.split 80 .thin (.split 84 .thin .thin)))) (.split 15 .thin (.split 80 .thin (.split 84 .thin .thin))))))) (.split 1 .thin (.split 5 .thin (.split 7 .thin (.split 9 .thin .thin)))))) (.split 76 (.split 86 (.split 7 (.split 9 .thin (.split 11 .thin (.split 15 .thin (.split 74 .thin (.split 78 .thin (.split 80 .thin (.split 82 .thin .thin))))))) (.split 11 (.split 9 .thin (.split 15 .thin (.split 74 .thin (.split 78 .thin (.split 80 .thin (.split 82 .thin .thin)))))) (.split 9 .thin (.split 74 .thin (.split 78 .thin (.split 80 .thin (.split 82 .thin .thin))))))) (.split 7 .thin (.split 11 .thin .thin))) (.split 86 (.split 7 .thin (.split 11 .thin .thin)) .thin))) (.split 3 (.split 86 (.split 1 (.split 5 .thin (.split 7 .thin (.split 9 .thin (.split 74 .thin (.split 78 .thin (.split 80 .thin (.split 82 .thin .thin))))))) (.split 5 (.split 7 .thin (.split 9 .thin (.split 74 .thin (.split 78 .thin (.split 80 .thin (.split 82 .thin .thin)))))) (.split 7 .thin (.split 74 .thin (.split 78 .thin (.split 80 .thin (.split 82 .thin .thin))))))) (.split 1 .thin (.split 5 .thin .thin))) (.split 86 (.split 7 .thin (.split 9 .thin (.split 74 .thin (.split 78 .thin (.split 80 .thin (.split 82 .thin .thin)))))) .thin))) (.split 13 (.split 86 (.split 1 .thin (.split 5 .thin (.split 7 .thin (.split 9 .thin .thin)))) .thin) (.split 86 .thin .thin))) (.split 3 (.split 72 (.split 76 (.split 1 .thin (.split 5 .thin (.split 9 .thin .thin))) .thin) (.split 13 .thin .thin)) (.split 76 .thin .thin)))

private theorem p10_10 {s : Nat → Bool} (free : Free s 90)
    (hl : prefix s = 7744967) (hr : prefix (reflect s) = 7744967) : Result s winners := by
  have held := held_pair (seed := 812597237312244359541903381) hl hr (by decide) (by decide +kernel)
  exact sound p10_10Tree winners 812597237312244359541903381 0 (by decide +kernel) free held (by simp)

private def p10_11Tree : Tree := (.split 13 (.split 72 (.split 17 (.split 3 (.split 84 (.split 76 (.split 86 (.split 1 .thin (.split 5 .thin (.split 7 .thin (.split 9 .thin .thin)))) (.split 1 .thin (.split 5 .thin (.split 7 .thin (.split 9 .thin .thin))))) (.split 86 (.split 1 .thin (.split 5 .thin (.split 7 .thin (.split 9 .thin .thin)))) (.split 1 .thin (.split 5 .thin (.split 7 .thin (.split 9 .thin .thin)))))) (.split 76 (.split 1 .thin (.split 5 .thin (.split 7 .thin (.split 11 .thin (.split 15 .thin (.split 78 .thin (.split 80 .thin .thin))))))) (.split 80 .thin .thin))) (.split 84 (.split 76 (.split 86 .thin .thin) (.split 86 .thin .thin)) (.split 76 .thin .thin))) (.split 3 (.split 84 (.split 76 .thin .thin) .thin) (.split 84 .thin .thin))) (.split 17 (.split 84 (.split 86 .thin .thin) .thin) (.split 84 .thin .thin))) (.split 3 (.split 84 (.split 7 (.split 72 .thin .thin) (.split 72 .thin .thin)) (.split 7 .thin .thin)) (.split 84 .thin .thin)))

private theorem p10_11 {s : Nat → Bool} (free : Free s 90)
    (hl : prefix s = 7744967) (hr : prefix (reflect s) = 7769799) : Result s winners := by
  have held := held_pair (seed := 812590145115608770522730517) hl hr (by decide) (by decide +kernel)
  exact sound p10_11Tree winners 812590145115608770522730517 0 (by decide +kernel) free held (by simp)

theorem left10 {s : Nat → Bool} (free : Free s 90) (hl : prefix s = 7744967)
    (membership : prefix (reflect s) ∈ prefixes) : Result s winners := by
  simp only [prefixes, List.mem_cons, List.not_mem_nil, or_false] at membership
  rcases membership with h | h | h | h | h | h | h | h | h | h | h | h
  · exact p10_00 free hl h
  · exact p10_01 free hl h
  · exact p10_02 free hl h
  · exact p10_03 free hl h
  · exact p10_04 free hl h
  · exact p10_05 free hl h
  · exact p10_06 free hl h
  · exact p10_07 free hl h
  · exact p10_08 free hl h
  · exact p10_09 free hl h
  · exact p10_10 free hl h
  · exact p10_11 free hl h

end Erdos142Interval90.Bilateral
