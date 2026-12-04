import SecondThreeUpper
import PrattSteps
import WitnessLower

namespace HouZengExactN923076444540835

open HouZengCertificate HouZengPratt OMA.S_oeis_a154404

set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

private theorem prime2 : Nat.Prime 2 := by norm_num
private theorem prime3 : Nat.Prime 3 := by norm_num
private theorem prime5 : Nat.Prime 5 := by norm_num
private theorem prime7 : Nat.Prime 7 := by norm_num
private theorem prime23 : Nat.Prime 23 := by norm_num
private theorem prime43 : Nat.Prime 43 := by norm_num
private theorem prime53 : Nat.Prime 53 := by norm_num
private theorem prime59 : Nat.Prime 59 := by norm_num
private theorem prime163 : Nat.Prime 163 := by norm_num
private theorem prime487 : Nat.Prime 487 := by norm_num
private theorem prime853 : Nat.Prime 853 := by norm_num
private theorem prime2251 : Nat.Prime 2251 := by norm_num
private theorem prime27943 : Nat.Prime 27943 := by norm_num
private theorem prime32363 : Nat.Prime 32363 := by norm_num
private theorem power57467_1 : (2 : ZMod 57467) ^ 57466 = (1 : ℕ) := by
  let steps : List (Bool × ℕ) := [(true, 2), (true, 8), (true, 128), (false, 16384), (false, 7099), (false, 54709), (false, 20920), (false, 35195), (false, 44307), (true, 17591), (true, 24439), (true, 20380), (true, 3315), (false, 13028), (true, 57466), (false, 1)]
  exact chain_sound 57467 2 0 1 steps (by simp) (by decide)

private theorem power57467_2 : (2 : ZMod 57467) ^ 28733 = (57466 : ℕ) := by
  let steps : List (Bool × ℕ) := [(true, 2), (true, 8), (true, 128), (false, 16384), (false, 7099), (false, 54709), (false, 20920), (false, 35195), (false, 44307), (true, 17591), (true, 24439), (true, 20380), (true, 3315), (false, 13028), (true, 57466)]
  exact chain_sound 57467 2 0 1 steps (by simp) (by decide)

private theorem power57467_59 : (2 : ZMod 57467) ^ 974 = (40207 : ℕ) := by
  let steps : List (Bool × ℕ) := [(true, 2), (true, 8), (true, 128), (true, 32768), (false, 28396), (false, 13339), (true, 22178), (true, 7262), (true, 21343), (false, 40207)]
  exact chain_sound 57467 2 0 1 steps (by simp) (by decide)

private theorem power57467_487 : (2 : ZMod 57467) ^ 118 = (17139 : ℕ) := by
  let steps : List (Bool × ℕ) := [(true, 2), (true, 8), (true, 128), (false, 16384), (true, 14198), (true, 35403), (false, 17139)]
  exact chain_sound 57467 2 0 1 steps (by simp) (by decide)

theorem prime57467 : Nat.Prime 57467 := by
  apply lucas_primality 57467 (2 : ZMod 57467) power57467_1
  intro q hq hd
  change q ∣ (2 * (59 * 487)) at hd
  simp only [hq.dvd_mul, Nat.prime_dvd_prime_iff_eq hq prime2, Nat.prime_dvd_prime_iff_eq hq prime59, Nat.prime_dvd_prime_iff_eq hq prime487] at hd
  rcases hd with h | h | h
  · subst q
    change (2 : ZMod 57467) ^ 28733 ≠ 1
    rw [power57467_2]
    decide
  · subst q
    change (2 : ZMod 57467) ^ 974 ≠ 1
    rw [power57467_59]
    decide
  · subst q
    change (2 : ZMod 57467) ^ 118 ≠ 1
    rw [power57467_487]
    decide

private theorem power62423_1 : (5 : ZMod 62423) ^ 62422 = (1 : ℕ) := by
  let steps : List (Bool × ℕ) := [(true, 5), (true, 125), (true, 15702), (true, 34616), (false, 57971), (false, 32213), (true, 36777), (true, 18094), (true, 45851), (true, 37189), (false, 40156), (true, 29423), (false, 30765), (true, 13649), (true, 62422), (false, 1)]
  exact chain_sound 62423 5 0 1 steps (by simp) (by decide)

private theorem power62423_2 : (5 : ZMod 62423) ^ 31211 = (62422 : ℕ) := by
  let steps : List (Bool × ℕ) := [(true, 5), (true, 125), (true, 15702), (true, 34616), (false, 57971), (false, 32213), (true, 36777), (true, 18094), (true, 45851), (true, 37189), (false, 40156), (true, 29423), (false, 30765), (true, 13649), (true, 62422)]
  exact chain_sound 62423 5 0 1 steps (by simp) (by decide)

private theorem power62423_23 : (5 : ZMod 62423) ^ 2714 = (60560 : ℕ) := by
  let steps : List (Bool × ℕ) := [(true, 5), (false, 25), (true, 3125), (false, 27637), (true, 42128), (false, 20071), (false, 29422), (true, 46869), (true, 1686), (false, 33561), (true, 25391), (false, 60560)]
  exact chain_sound 62423 5 0 1 steps (by simp) (by decide)

private theorem power62423_59 : (5 : ZMod 62423) ^ 1058 = (29852 : ℕ) := by
  let steps : List (Bool × ℕ) := [(true, 5), (false, 25), (false, 625), (false, 16087), (false, 48234), (true, 5307), (false, 11476), (false, 48469), (false, 16779), (true, 35555), (false, 29852)]
  exact chain_sound 62423 5 0 1 steps (by simp) (by decide)

theorem prime62423 : Nat.Prime 62423 := by
  apply lucas_primality 62423 (5 : ZMod 62423) power62423_1
  intro q hq hd
  change q ∣ (2 * (23 * (23 * 59))) at hd
  simp only [hq.dvd_mul, Nat.prime_dvd_prime_iff_eq hq prime2, Nat.prime_dvd_prime_iff_eq hq prime23, Nat.prime_dvd_prime_iff_eq hq prime59] at hd
  rcases hd with h | h | h | h
  · subst q
    change (5 : ZMod 62423) ^ 31211 ≠ 1
    rw [power62423_2]
    decide
  · subst q
    change (5 : ZMod 62423) ^ 2714 ≠ 1
    rw [power62423_23]
    decide
  · subst q
    change (5 : ZMod 62423) ^ 2714 ≠ 1
    rw [power62423_23]
    decide
  · subst q
    change (5 : ZMod 62423) ^ 1058 ≠ 1
    rw [power62423_59]
    decide

private theorem power366791_1 : (43 : ZMod 366791) ^ 366790 = (1 : ℕ) := by
  let steps : List (Bool × ℕ) := [(true, 43), (false, 1849), (true, 292043), (true, 190971), (false, 260502), (false, 188721), (true, 215879), (true, 139018), (false, 153325), (false, 186853), (false, 308692), (true, 65714), (true, 237478), (false, 217070), (false, 312667), (false, 214450), (true, 42936), (true, 366790), (false, 1)]
  exact chain_sound 366791 43 0 1 steps (by simp) (by decide)

private theorem power366791_2 : (43 : ZMod 366791) ^ 183395 = (366790 : ℕ) := by
  let steps : List (Bool × ℕ) := [(true, 43), (false, 1849), (true, 292043), (true, 190971), (false, 260502), (false, 188721), (true, 215879), (true, 139018), (false, 153325), (false, 186853), (false, 308692), (true, 65714), (true, 237478), (false, 217070), (false, 312667), (false, 214450), (true, 42936), (true, 366790)]
  exact chain_sound 366791 43 0 1 steps (by simp) (by decide)

private theorem power366791_5 : (43 : ZMod 366791) ^ 73358 = (314542 : ℕ) := by
  let steps : List (Bool × ℕ) := [(true, 43), (false, 1849), (false, 117682), (false, 125337), (true, 154362), (true, 218939), (true, 330905), (true, 77185), (false, 104803), (true, 61219), (false, 262314), (false, 110160), (false, 312156), (true, 169717), (true, 73085), (true, 84385), (false, 314542)]
  exact chain_sound 366791 43 0 1 steps (by simp) (by decide)

private theorem power366791_43 : (43 : ZMod 366791) ^ 8530 = (353416 : ℕ) := by
  let steps : List (Bool × ℕ) := [(true, 43), (false, 1849), (false, 117682), (false, 125337), (false, 71830), (true, 97321), (false, 99839), (true, 324016), (false, 147117), (true, 195716), (false, 34944), (false, 35897), (true, 285772), (false, 353416)]
  exact chain_sound 366791 43 0 1 steps (by simp) (by decide)

private theorem power366791_853 : (43 : ZMod 366791) ^ 430 = (99372 : ℕ) := by
  let steps : List (Bool × ℕ) := [(true, 43), (true, 79507), (false, 86955), (true, 252437), (false, 4584), (true, 155175), (true, 254840), (true, 354390), (false, 99372)]
  exact chain_sound 366791 43 0 1 steps (by simp) (by decide)

theorem prime366791 : Nat.Prime 366791 := by
  apply lucas_primality 366791 (43 : ZMod 366791) power366791_1
  intro q hq hd
  change q ∣ (2 * (5 * (43 * 853))) at hd
  simp only [hq.dvd_mul, Nat.prime_dvd_prime_iff_eq hq prime2, Nat.prime_dvd_prime_iff_eq hq prime5, Nat.prime_dvd_prime_iff_eq hq prime43, Nat.prime_dvd_prime_iff_eq hq prime853] at hd
  rcases hd with h | h | h | h
  · subst q
    change (43 : ZMod 366791) ^ 183395 ≠ 1
    rw [power366791_2]
    decide
  · subst q
    change (43 : ZMod 366791) ^ 73358 ≠ 1
    rw [power366791_5]
    decide
  · subst q
    change (43 : ZMod 366791) ^ 8530 ≠ 1
    rw [power366791_43]
    decide
  · subst q
    change (43 : ZMod 366791) ^ 430 ≠ 1
    rw [power366791_853]
    decide

private theorem power2200747_1 : (2 : ZMod 2200747) ^ 2200746 = (1 : ℕ) := by
  let steps : List (Bool × ℕ) := [(true, 2), (false, 4), (false, 16), (false, 256), (false, 65536), (true, 419051), (true, 1271207), (false, 528942), (false, 874001), (true, 1330096), (false, 1264880), (true, 705740), (false, 288054), (false, 342775), (true, 238831), (false, 1285815), (true, 454974), (false, 1278603), (true, 1445318), (false, 1670965), (true, 2200746), (false, 1)]
  exact chain_sound 2200747 2 0 1 steps (by simp) (by decide)

private theorem power2200747_2 : (2 : ZMod 2200747) ^ 1100373 = (2200746 : ℕ) := by
  let steps : List (Bool × ℕ) := [(true, 2), (false, 4), (false, 16), (false, 256), (false, 65536), (true, 419051), (true, 1271207), (false, 528942), (false, 874001), (true, 1330096), (false, 1264880), (true, 705740), (false, 288054), (false, 342775), (true, 238831), (false, 1285815), (true, 454974), (false, 1278603), (true, 1445318), (false, 1670965), (true, 2200746)]
  exact chain_sound 2200747 2 0 1 steps (by simp) (by decide)

private theorem power2200747_3 : (2 : ZMod 2200747) ^ 733582 = (816296 : ℕ) := by
  let steps : List (Bool × ℕ) := [(true, 2), (false, 4), (true, 32), (true, 2048), (false, 1993557), (false, 2125865), (true, 1821883), (true, 1619324), (false, 359753), (false, 691433), (false, 318944), (true, 293110), (true, 1421428), (false, 154918), (false, 440689), (false, 1875706), (true, 780904), (true, 1138237), (true, 816297), (false, 816296)]
  exact chain_sound 2200747 2 0 1 steps (by simp) (by decide)

private theorem power2200747_366791 : (2 : ZMod 2200747) ^ 6 = (64 : ℕ) := by
  let steps : List (Bool × ℕ) := [(true, 2), (true, 8), (false, 64)]
  exact chain_sound 2200747 2 0 1 steps (by simp) (by decide)

theorem prime2200747 : Nat.Prime 2200747 := by
  apply lucas_primality 2200747 (2 : ZMod 2200747) power2200747_1
  intro q hq hd
  change q ∣ (2 * (3 * 366791)) at hd
  simp only [hq.dvd_mul, Nat.prime_dvd_prime_iff_eq hq prime2, Nat.prime_dvd_prime_iff_eq hq prime3, Nat.prime_dvd_prime_iff_eq hq prime366791] at hd
  rcases hd with h | h | h
  · subst q
    change (2 : ZMod 2200747) ^ 1100373 ≠ 1
    rw [power2200747_2]
    decide
  · subst q
    change (2 : ZMod 2200747) ^ 733582 ≠ 1
    rw [power2200747_3]
    decide
  · subst q
    change (2 : ZMod 2200747) ^ 6 ≠ 1
    rw [power2200747_366791]
    decide

private theorem power2621767_1 : (3 : ZMod 2621767) ^ 2621766 = (1 : ℕ) := by
  let steps : List (Bool × ℕ) := [(true, 3), (false, 9), (true, 243), (false, 59049), (false, 2456058), (false, 1706890), (false, 810379), (false, 816646), (false, 1330458), (false, 1038510), (false, 2459912), (false, 345161), (false, 401674), (true, 626822), (false, 2573530), (true, 1280753), (false, 1371090), (false, 2196090), (false, 103891), (true, 1197193), (true, 2621766), (false, 1)]
  exact chain_sound 2621767 3 0 1 steps (by simp) (by decide)

private theorem power2621767_2 : (3 : ZMod 2621767) ^ 1310883 = (2621766 : ℕ) := by
  let steps : List (Bool × ℕ) := [(true, 3), (false, 9), (true, 243), (false, 59049), (false, 2456058), (false, 1706890), (false, 810379), (false, 816646), (false, 1330458), (false, 1038510), (false, 2459912), (false, 345161), (false, 401674), (true, 626822), (false, 2573530), (true, 1280753), (false, 1371090), (false, 2196090), (false, 103891), (true, 1197193), (true, 2621766)]
  exact chain_sound 2621767 3 0 1 steps (by simp) (by decide)

private theorem power2621767_3 : (3 : ZMod 2621767) ^ 873922 = (1795789 : ℕ) := by
  let steps : List (Bool × ℕ) := [(true, 3), (true, 27), (false, 729), (true, 1594323), (false, 2421188), (true, 140111), (false, 1922792), (true, 1932292), (false, 2226719), (true, 1481353), (false, 840444), (true, 417192), (true, 1622406), (true, 1410295), (false, 1861951), (false, 2016922), (false, 1350379), (false, 598597), (true, 1795790), (false, 1795789)]
  exact chain_sound 2621767 3 0 1 steps (by simp) (by decide)

private theorem power2621767_7 : (3 : ZMod 2621767) ^ 374538 = (974739 : ℕ) := by
  let steps : List (Bool × ℕ) := [(true, 3), (false, 9), (true, 243), (true, 177147), (false, 1130386), (true, 535084), (true, 1356628), (false, 1044656), (true, 42593), (true, 2324422), (true, 601452), (false, 962945), (false, 1763999), (false, 1116245), (false, 267974), (true, 2221405), (false, 140198), (true, 276015), (false, 974739)]
  exact chain_sound 2621767 3 0 1 steps (by simp) (by decide)

private theorem power2621767_62423 : (3 : ZMod 2621767) ^ 42 = (2253175 : ℕ) := by
  let steps : List (Bool × ℕ) := [(true, 3), (false, 9), (true, 243), (false, 59049), (true, 2124640), (false, 2253175)]
  exact chain_sound 2621767 3 0 1 steps (by simp) (by decide)

theorem prime2621767 : Nat.Prime 2621767 := by
  apply lucas_primality 2621767 (3 : ZMod 2621767) power2621767_1
  intro q hq hd
  change q ∣ (2 * (3 * (7 * 62423))) at hd
  simp only [hq.dvd_mul, Nat.prime_dvd_prime_iff_eq hq prime2, Nat.prime_dvd_prime_iff_eq hq prime3, Nat.prime_dvd_prime_iff_eq hq prime7, Nat.prime_dvd_prime_iff_eq hq prime62423] at hd
  rcases hd with h | h | h | h
  · subst q
    change (3 : ZMod 2621767) ^ 1310883 ≠ 1
    rw [power2621767_2]
    decide
  · subst q
    change (3 : ZMod 2621767) ^ 873922 ≠ 1
    rw [power2621767_3]
    decide
  · subst q
    change (3 : ZMod 2621767) ^ 374538 ≠ 1
    rw [power2621767_7]
    decide
  · subst q
    change (3 : ZMod 2621767) ^ 42 ≠ 1
    rw [power2621767_62423]
    decide

private theorem power198067231_1 : (3 : ZMod 198067231) ^ 198067230 = (1 : ℕ) := by
  let steps : List (Bool × ℕ) := [(true, 3), (false, 9), (true, 243), (true, 177147), (true, 61244102), (true, 25402223), (false, 962841), (false, 108150201), (true, 4476966), (true, 27574026), (true, 72307214), (false, 35870236), (false, 180303970), (true, 186608397), (false, 167192726), (false, 65437021), (false, 134399301), (true, 149914066), (false, 177797817), (false, 69245175), (false, 138697298), (false, 148859738), (false, 120554812), (true, 50467747), (true, 65679786), (true, 142809479), (true, 198067230), (false, 1)]
  exact chain_sound 198067231 3 0 1 steps (by simp) (by decide)

private theorem power198067231_2 : (3 : ZMod 198067231) ^ 99033615 = (198067230 : ℕ) := by
  let steps : List (Bool × ℕ) := [(true, 3), (false, 9), (true, 243), (true, 177147), (true, 61244102), (true, 25402223), (false, 962841), (false, 108150201), (true, 4476966), (true, 27574026), (true, 72307214), (false, 35870236), (false, 180303970), (true, 186608397), (false, 167192726), (false, 65437021), (false, 134399301), (true, 149914066), (false, 177797817), (false, 69245175), (false, 138697298), (false, 148859738), (false, 120554812), (true, 50467747), (true, 65679786), (true, 142809479), (true, 198067230)]
  exact chain_sound 198067231 3 0 1 steps (by simp) (by decide)

private theorem power198067231_3 : (3 : ZMod 198067231) ^ 66022410 = (16146987 : ℕ) := by
  let steps : List (Bool × ℕ) := [(true, 3), (true, 27), (true, 2187), (true, 14348907), (true, 142208754), (false, 121303587), (true, 145985352), (true, 121684184), (true, 108670580), (true, 151714744), (false, 144492955), (true, 128550875), (true, 73863315), (false, 91616347), (true, 123566479), (true, 78140393), (false, 87399022), (false, 114215337), (false, 20589831), (false, 20048471), (false, 188493845), (false, 50376676), (true, 2439711), (false, 71404740), (true, 16146988), (false, 16146987)]
  exact chain_sound 198067231 3 0 1 steps (by simp) (by decide)

private theorem power198067231_5 : (3 : ZMod 198067231) ^ 39613446 = (143261481 : ℕ) := by
  let steps : List (Bool × ℕ) := [(true, 3), (false, 9), (false, 81), (true, 19683), (false, 189353258), (true, 81019853), (true, 94976350), (true, 57790433), (false, 158887731), (false, 97898909), (false, 171356450), (true, 174601325), (true, 164476278), (true, 44905756), (false, 85641454), (true, 88330708), (false, 95421514), (false, 44055447), (false, 24472630), (false, 66103261), (false, 110649028), (false, 5187232), (false, 140557705), (true, 27224731), (true, 136170865), (false, 143261481)]
  exact chain_sound 198067231 3 0 1 steps (by simp) (by decide)

private theorem power198067231_2200747 : (3 : ZMod 198067231) ^ 90 = (80705944 : ℕ) := by
  let steps : List (Bool × ℕ) := [(true, 3), (false, 9), (true, 243), (true, 177147), (false, 86437111), (true, 156874760), (false, 80705944)]
  exact chain_sound 198067231 3 0 1 steps (by simp) (by decide)

theorem prime198067231 : Nat.Prime 198067231 := by
  apply lucas_primality 198067231 (3 : ZMod 198067231) power198067231_1
  intro q hq hd
  change q ∣ (2 * (3 * (3 * (5 * 2200747)))) at hd
  simp only [hq.dvd_mul, Nat.prime_dvd_prime_iff_eq hq prime2, Nat.prime_dvd_prime_iff_eq hq prime3, Nat.prime_dvd_prime_iff_eq hq prime5, Nat.prime_dvd_prime_iff_eq hq prime2200747] at hd
  rcases hd with h | h | h | h | h
  · subst q
    change (3 : ZMod 198067231) ^ 99033615 ≠ 1
    rw [power198067231_2]
    decide
  · subst q
    change (3 : ZMod 198067231) ^ 66022410 ≠ 1
    rw [power198067231_3]
    decide
  · subst q
    change (3 : ZMod 198067231) ^ 66022410 ≠ 1
    rw [power198067231_3]
    decide
  · subst q
    change (3 : ZMod 198067231) ^ 39613446 ≠ 1
    rw [power198067231_5]
    decide
  · subst q
    change (3 : ZMod 198067231) ^ 90 ≠ 1
    rw [power198067231_2200747]
    decide

private theorem power5128202469671_1 : (7 : ZMod 5128202469671) ^ 5128202469670 = (1 : ℕ) := by
  let steps : List (Bool × ℕ) := [(true, 7), (false, 49), (false, 2401), (true, 40353607), (false, 2773415024742), (true, 1673041393555), (false, 4910989765859), (true, 279744544369), (false, 1987334624010), (true, 1640788996302), (false, 3808131781024), (false, 1876624417130), (false, 1620387791668), (false, 846077325594), (false, 5007612947709), (false, 2129810606687), (false, 4394801313023), (false, 567635060478), (false, 3998349417215), (true, 3953992771741), (false, 4243764756821), (true, 4566264977828), (false, 4568168482354), (true, 2471822164335), (true, 745759946475), (true, 1568453718007), (true, 2687336966528), (true, 4836550467723), (true, 505796359658), (false, 2558188695191), (false, 862887683500), (false, 1162414490085), (false, 3974803353473), (false, 647356965987), (true, 4410392666187), (false, 4064867420904), (false, 442245976400), (true, 3935612446559), (false, 3344565823247), (false, 1196674991419), (true, 4760718721177), (true, 5128202469670), (false, 1)]
  exact chain_sound 5128202469671 7 0 1 steps (by simp) (by decide)

private theorem power5128202469671_2 : (7 : ZMod 5128202469671) ^ 2564101234835 = (5128202469670 : ℕ) := by
  let steps : List (Bool × ℕ) := [(true, 7), (false, 49), (false, 2401), (true, 40353607), (false, 2773415024742), (true, 1673041393555), (false, 4910989765859), (true, 279744544369), (false, 1987334624010), (true, 1640788996302), (false, 3808131781024), (false, 1876624417130), (false, 1620387791668), (false, 846077325594), (false, 5007612947709), (false, 2129810606687), (false, 4394801313023), (false, 567635060478), (false, 3998349417215), (true, 3953992771741), (false, 4243764756821), (true, 4566264977828), (false, 4568168482354), (true, 2471822164335), (true, 745759946475), (true, 1568453718007), (true, 2687336966528), (true, 4836550467723), (true, 505796359658), (false, 2558188695191), (false, 862887683500), (false, 1162414490085), (false, 3974803353473), (false, 647356965987), (true, 4410392666187), (false, 4064867420904), (false, 442245976400), (true, 3935612446559), (false, 3344565823247), (false, 1196674991419), (true, 4760718721177), (true, 5128202469670)]
  exact chain_sound 5128202469671 7 0 1 steps (by simp) (by decide)

private theorem power5128202469671_5 : (7 : ZMod 5128202469671) ^ 1025640493934 = (3397587185454 : ℕ) := by
  let steps : List (Bool × ℕ) := [(true, 7), (true, 343), (true, 823543), (false, 678223072849), (true, 2356409272101), (true, 735140094970), (true, 3062701651920), (false, 2305069342673), (true, 228923577366), (true, 2220767655714), (false, 1750624730706), (false, 4039691039732), (true, 2069486946778), (true, 3499430665166), (false, 4696082697378), (false, 3654034066910), (true, 2188126538234), (true, 2327456928828), (true, 5126671092042), (false, 709626052683), (true, 4633619108838), (true, 1222127050497), (true, 2101785313578), (true, 3757190643309), (true, 2038384930341), (true, 4740777591063), (true, 849035068773), (true, 1790111655118), (false, 2036512269730), (false, 3089586539510), (true, 5006367982382), (true, 4101863031304), (false, 291348216127), (true, 4717501109267), (true, 1718140628289), (false, 1979262145668), (true, 554972926791), (true, 463081771871), (true, 1177951821774), (false, 3397587185454)]
  exact chain_sound 5128202469671 7 0 1 steps (by simp) (by decide)

private theorem power5128202469671_7 : (7 : ZMod 5128202469671) ^ 732600352810 = (2487657966506 : ℕ) := by
  let steps : List (Bool × ℕ) := [(true, 7), (false, 49), (true, 16807), (false, 282475249), (true, 2563896597371), (false, 872560272792), (true, 1994458067453), (false, 4773303149513), (true, 2895148092332), (false, 1880016402119), (false, 3662647934484), (true, 957322576054), (false, 3921551346929), (false, 3882763176863), (true, 4402662370306), (false, 2248687398722), (false, 3419806926351), (true, 81417642739), (true, 2169020363327), (false, 3214560234980), (false, 4677734726608), (false, 4210155147276), (true, 4411867958149), (false, 3859907941494), (false, 2440059132058), (true, 3305417008057), (false, 4491112859509), (false, 2315942994965), (false, 3707606620560), (false, 1749309614241), (false, 1078626685042), (false, 810462516573), (false, 2911061120558), (false, 1490886975546), (true, 4597622495941), (false, 3281789862880), (true, 4592135732573), (false, 3505540702493), (true, 2216306697079), (false, 2487657966506)]
  exact chain_sound 5128202469671 7 0 1 steps (by simp) (by decide)

private theorem power5128202469671_27943 : (7 : ZMod 5128202469671) ^ 183523690 = (5036931382791 : ℕ) := by
  let steps : List (Bool × ℕ) := [(true, 7), (false, 49), (true, 16807), (false, 282475249), (true, 2563896597371), (true, 979719439873), (true, 292598381448), (true, 4434800801538), (false, 685821862737), (false, 4090710190637), (false, 4716976257418), (false, 3763833943924), (false, 1333109486989), (true, 1203666139661), (false, 261132597065), (true, 4984854743806), (true, 4936170668998), (false, 2259855160240), (false, 3125405564039), (true, 2519531352543), (false, 2768904304564), (true, 1937035608007), (true, 3092299833151), (false, 694011759498), (true, 1197714378215), (false, 2253924109131), (true, 4305333477805), (false, 5036931382791)]
  exact chain_sound 5128202469671 7 0 1 steps (by simp) (by decide)

private theorem power5128202469671_2621767 : (7 : ZMod 5128202469671) ^ 1956010 = (2239697157431 : ℕ) := by
  let steps : List (Bool × ℕ) := [(true, 7), (true, 343), (true, 823543), (false, 678223072849), (true, 2356409272101), (true, 735140094970), (true, 3062701651920), (false, 2305069342673), (true, 228923577366), (true, 2220767655714), (false, 1750624730706), (false, 4039691039732), (false, 1028241345207), (true, 4257704682694), (false, 4782012998676), (true, 331131402442), (false, 3236520774532), (true, 4892062462879), (false, 2783686211300), (true, 3008214767146), (false, 2239697157431)]
  exact chain_sound 5128202469671 7 0 1 steps (by simp) (by decide)

theorem prime5128202469671 : Nat.Prime 5128202469671 := by
  apply lucas_primality 5128202469671 (7 : ZMod 5128202469671) power5128202469671_1
  intro q hq hd
  change q ∣ (2 * (5 * (7 * (27943 * 2621767)))) at hd
  simp only [hq.dvd_mul, Nat.prime_dvd_prime_iff_eq hq prime2, Nat.prime_dvd_prime_iff_eq hq prime5, Nat.prime_dvd_prime_iff_eq hq prime7, Nat.prime_dvd_prime_iff_eq hq prime27943, Nat.prime_dvd_prime_iff_eq hq prime2621767] at hd
  rcases hd with h | h | h | h | h
  · subst q
    change (7 : ZMod 5128202469671) ^ 2564101234835 ≠ 1
    rw [power5128202469671_2]
    decide
  · subst q
    change (7 : ZMod 5128202469671) ^ 1025640493934 ≠ 1
    rw [power5128202469671_5]
    decide
  · subst q
    change (7 : ZMod 5128202469671) ^ 732600352810 ≠ 1
    rw [power5128202469671_7]
    decide
  · subst q
    change (7 : ZMod 5128202469671) ^ 183523690 ≠ 1
    rw [power5128202469671_27943]
    decide
  · subst q
    change (7 : ZMod 5128202469671) ^ 1956010 ≠ 1
    rw [power5128202469671_2621767]
    decide

private theorem power92307644454079_1 : (6 : ZMod 92307644454079) ^ 92307644454078 = (1 : ℕ) := by
  let steps : List (Bool × ℕ) := [(true, 6), (false, 36), (true, 7776), (false, 60466176), (false, 56160306353895), (true, 20776342585672), (true, 31254323034061), (true, 38283873352989), (true, 14620248073169), (true, 8820584324727), (true, 19387208274772), (false, 37675762198122), (true, 46083247317874), (false, 70461661569837), (false, 85854682695938), (false, 8009640679192), (false, 26842381256597), (false, 72930109276653), (false, 54717506597417), (true, 39039276424923), (true, 19334459063620), (false, 74196102075935), (false, 70577706200534), (false, 46045756978393), (true, 68591142160694), (false, 38541004278526), (true, 90606175012737), (true, 84577353035024), (false, 231257575120), (true, 35932290674895), (true, 14566535528174), (true, 46882571477286), (false, 59706015865173), (false, 61650432075235), (true, 85626277872476), (false, 61053218373073), (true, 51061279017272), (false, 80346784673180), (false, 31818865061612), (true, 29955550759226), (false, 35177362442662), (true, 7107098477168), (true, 48122831060595), (true, 60511868229454), (true, 71895676750126), (true, 92307644454078), (false, 1)]
  exact chain_sound 92307644454079 6 0 1 steps (by simp) (by decide)

private theorem power92307644454079_2 : (6 : ZMod 92307644454079) ^ 46153822227039 = (92307644454078 : ℕ) := by
  let steps : List (Bool × ℕ) := [(true, 6), (false, 36), (true, 7776), (false, 60466176), (false, 56160306353895), (true, 20776342585672), (true, 31254323034061), (true, 38283873352989), (true, 14620248073169), (true, 8820584324727), (true, 19387208274772), (false, 37675762198122), (true, 46083247317874), (false, 70461661569837), (false, 85854682695938), (false, 8009640679192), (false, 26842381256597), (false, 72930109276653), (false, 54717506597417), (true, 39039276424923), (true, 19334459063620), (false, 74196102075935), (false, 70577706200534), (false, 46045756978393), (true, 68591142160694), (false, 38541004278526), (true, 90606175012737), (true, 84577353035024), (false, 231257575120), (true, 35932290674895), (true, 14566535528174), (true, 46882571477286), (false, 59706015865173), (false, 61650432075235), (true, 85626277872476), (false, 61053218373073), (true, 51061279017272), (false, 80346784673180), (false, 31818865061612), (true, 29955550759226), (false, 35177362442662), (true, 7107098477168), (true, 48122831060595), (true, 60511868229454), (true, 71895676750126), (true, 92307644454078)]
  exact chain_sound 92307644454079 6 0 1 steps (by simp) (by decide)

private theorem power92307644454079_3 : (6 : ZMod 92307644454079) ^ 30769214818026 = (91704780401448 : ℕ) := by
  let steps : List (Bool × ℕ) := [(true, 6), (true, 216), (false, 46656), (true, 13060694016), (true, 7361931939914), (true, 16483680149559), (true, 11582684537881), (true, 57934611075703), (true, 39300408053381), (true, 24696171005455), (true, 73030499946714), (false, 8377828099845), (false, 9815566987896), (false, 48402584610363), (false, 14278028411873), (false, 70320540422594), (false, 92100737535794), (false, 73915616344627), (true, 24914425022762), (false, 53283843632586), (false, 37352078508990), (false, 47395734174798), (false, 43952549056302), (false, 77919454152378), (true, 11096175917974), (true, 8429902668366), (true, 20634801161868), (true, 68693547488790), (false, 68042503052145), (true, 56304972419384), (false, 43575031052813), (false, 17007524709200), (false, 43664350083818), (false, 49809352271453), (true, 85740813530846), (true, 41272561472947), (false, 36384768952176), (true, 36512276606543), (true, 8011773088648), (true, 7487409420739), (false, 18506833533329), (true, 89030385636116), (false, 61393565876954), (true, 91704780401449), (false, 91704780401448)]
  exact chain_sound 92307644454079 6 0 1 steps (by simp) (by decide)

private theorem power92307644454079_5128202469671 : (6 : ZMod 92307644454079) ^ 18 = (9252312214337 : ℕ) := by
  let steps : List (Bool × ℕ) := [(true, 6), (false, 36), (false, 1296), (true, 10077696), (false, 9252312214337)]
  exact chain_sound 92307644454079 6 0 1 steps (by simp) (by decide)

theorem prime92307644454079 : Nat.Prime 92307644454079 := by
  apply lucas_primality 92307644454079 (6 : ZMod 92307644454079) power92307644454079_1
  intro q hq hd
  change q ∣ (2 * (3 * (3 * 5128202469671))) at hd
  simp only [hq.dvd_mul, Nat.prime_dvd_prime_iff_eq hq prime2, Nat.prime_dvd_prime_iff_eq hq prime3, Nat.prime_dvd_prime_iff_eq hq prime5128202469671] at hd
  rcases hd with h | h | h | h
  · subst q
    change (6 : ZMod 92307644454079) ^ 46153822227039 ≠ 1
    rw [power92307644454079_2]
    decide
  · subst q
    change (6 : ZMod 92307644454079) ^ 30769214818026 ≠ 1
    rw [power92307644454079_3]
    decide
  · subst q
    change (6 : ZMod 92307644454079) ^ 30769214818026 ≠ 1
    rw [power92307644454079_3]
    decide
  · subst q
    change (6 : ZMod 92307644454079) ^ 18 ≠ 1
    rw [power92307644454079_5128202469671]
    decide

private theorem power153841195124473_1 : (10 : ZMod 153841195124473) ^ 153841195124472 = (1 : ℕ) := by
  let steps : List (Bool × ℕ) := [(true, 10), (false, 100), (false, 10000), (false, 100000000), (true, 3223169092550), (false, 88830621546768), (true, 85872129408596), (true, 137079946807067), (true, 136529079718071), (true, 96398181077833), (true, 50869875813722), (false, 68569681206882), (true, 70955817529874), (false, 14584894806326), (true, 66405173174125), (false, 142600361639906), (true, 45223315208608), (true, 11556882143575), (true, 5270271287219), (true, 44293023671261), (false, 72493254373302), (false, 2392245313608), (false, 82101373441754), (true, 78901884422771), (true, 79746944188059), (true, 115419082234324), (false, 29280374104886), (false, 137590590750147), (true, 39408317398983), (false, 14238855608155), (false, 66664157039164), (true, 41007264125076), (true, 1406072581980), (false, 118591637143754), (false, 78769924895229), (false, 54916503145983), (false, 8711280617308), (true, 71948275121092), (true, 65513623102168), (false, 98061955330202), (true, 56535815032054), (true, 88083201431418), (true, 61775890896786), (true, 115103320208745), (true, 98673266693571), (false, 24480141804606), (false, 153841195124472), (false, 1)]
  exact chain_sound 153841195124473 10 0 1 steps (by simp) (by decide)

private theorem power153841195124473_2 : (10 : ZMod 153841195124473) ^ 76920597562236 = (153841195124472 : ℕ) := by
  let steps : List (Bool × ℕ) := [(true, 10), (false, 100), (false, 10000), (false, 100000000), (true, 3223169092550), (false, 88830621546768), (true, 85872129408596), (true, 137079946807067), (true, 136529079718071), (true, 96398181077833), (true, 50869875813722), (false, 68569681206882), (true, 70955817529874), (false, 14584894806326), (true, 66405173174125), (false, 142600361639906), (true, 45223315208608), (true, 11556882143575), (true, 5270271287219), (true, 44293023671261), (false, 72493254373302), (false, 2392245313608), (false, 82101373441754), (true, 78901884422771), (true, 79746944188059), (true, 115419082234324), (false, 29280374104886), (false, 137590590750147), (true, 39408317398983), (false, 14238855608155), (false, 66664157039164), (true, 41007264125076), (true, 1406072581980), (false, 118591637143754), (false, 78769924895229), (false, 54916503145983), (false, 8711280617308), (true, 71948275121092), (true, 65513623102168), (false, 98061955330202), (true, 56535815032054), (true, 88083201431418), (true, 61775890896786), (true, 115103320208745), (true, 98673266693571), (false, 24480141804606), (false, 153841195124472)]
  exact chain_sound 153841195124473 10 0 1 steps (by simp) (by decide)

private theorem power153841195124473_3 : (10 : ZMod 153841195124473) ^ 51280398374824 = (118582905394453 : ℕ) := by
  let steps : List (Bool × ℕ) := [(true, 10), (false, 100), (true, 100000), (true, 100000000000), (true, 42213497166177), (false, 40067507057927), (true, 73066242201473), (false, 69299629325040), (true, 126007711212), (false, 151261322531283), (false, 153605162648861), (false, 40993075835022), (true, 8558039914481), (true, 118710953761994), (true, 72481034050064), (false, 20418213401311), (true, 98389258924293), (false, 60665647616451), (false, 119788868393798), (true, 30544948341596), (false, 97056461968531), (true, 75302125244727), (true, 837576255670), (true, 21749981824209), (true, 52080593805390), (false, 56940996030446), (true, 102386750494954), (true, 95927801230247), (false, 13867443043147), (true, 75182284988236), (true, 83302627688976), (true, 35977427579658), (false, 125202525287971), (true, 91413629616889), (false, 110090081920851), (true, 106603402157851), (true, 80987986731485), (true, 18193151793000), (true, 11524206379731), (false, 123309966296016), (true, 21490598711993), (false, 32260855981898), (true, 32479814381330), (false, 81637985191221), (false, 118582905394454), (false, 118582905394453)]
  exact chain_sound 153841195124473 10 0 1 steps (by simp) (by decide)

private theorem power153841195124473_32363 : (10 : ZMod 153841195124473) ^ 4753613544 = (80590312210218 : ℕ) := by
  let steps : List (Bool × ℕ) := [(true, 10), (false, 100), (false, 10000), (false, 100000000), (true, 3223169092550), (true, 119100239845315), (false, 89515318463595), (true, 16128314628603), (true, 104031646136598), (false, 113309186850741), (true, 152768400023915), (false, 86025690876776), (true, 93295502219850), (false, 35144349129108), (true, 119576535069899), (true, 148149773613802), (false, 8141805226839), (false, 41681549038646), (true, 109944926049097), (true, 20254928747916), (false, 138602216421328), (false, 38000081807029), (false, 111572026178181), (true, 93084667650451), (false, 73450606396373), (true, 20913236362045), (true, 66674411642995), (true, 75448384404959), (false, 14449953485459), (true, 26436757325172), (false, 138270448760677), (false, 61438784045100), (false, 80590312210218)]
  exact chain_sound 153841195124473 10 0 1 steps (by simp) (by decide)

private theorem power153841195124473_198067231 : (10 : ZMod 153841195124473) ^ 776712 = (67586026233899 : ℕ) := by
  let steps : List (Bool × ℕ) := [(true, 10), (false, 100), (true, 100000), (true, 100000000000), (true, 42213497166177), (true, 92992680330324), (false, 115297641516838), (true, 71091519027150), (true, 11772405056613), (false, 12140948079956), (true, 92280243540482), (false, 123779628935335), (false, 44772075587935), (false, 136228072907675), (false, 18584004618495), (false, 15406380300641), (true, 129288095911279), (false, 89856538728310), (false, 42571279496538), (false, 67586026233899)]
  exact chain_sound 153841195124473 10 0 1 steps (by simp) (by decide)

theorem prime153841195124473 : Nat.Prime 153841195124473 := by
  apply lucas_primality 153841195124473 (10 : ZMod 153841195124473) power153841195124473_1
  intro q hq hd
  change q ∣ (2 * (2 * (2 * (3 * (32363 * 198067231))))) at hd
  simp only [hq.dvd_mul, Nat.prime_dvd_prime_iff_eq hq prime2, Nat.prime_dvd_prime_iff_eq hq prime3, Nat.prime_dvd_prime_iff_eq hq prime32363, Nat.prime_dvd_prime_iff_eq hq prime198067231] at hd
  rcases hd with h | h | h | h | h | h
  · subst q
    change (10 : ZMod 153841195124473) ^ 76920597562236 ≠ 1
    rw [power153841195124473_2]
    decide
  · subst q
    change (10 : ZMod 153841195124473) ^ 76920597562236 ≠ 1
    rw [power153841195124473_2]
    decide
  · subst q
    change (10 : ZMod 153841195124473) ^ 76920597562236 ≠ 1
    rw [power153841195124473_2]
    decide
  · subst q
    change (10 : ZMod 153841195124473) ^ 51280398374824 ≠ 1
    rw [power153841195124473_3]
    decide
  · subst q
    change (10 : ZMod 153841195124473) ^ 4753613544 ≠ 1
    rw [power153841195124473_32363]
    decide
  · subst q
    change (10 : ZMod 153841195124473) ^ 776712 ≠ 1
    rw [power153841195124473_198067231]
    decide

private theorem power923047170746839_1 : (3 : ZMod 923047170746839) ^ 923047170746838 = (1 : ℕ) := by
  let steps : List (Bool × ℕ) := [(true, 3), (true, 27), (false, 729), (true, 1594323), (false, 2541865828329), (false, 149061393851114), (false, 157101692032491), (true, 32593958137189), (true, 722383494938010), (true, 823758561797141), (true, 158685816205087), (false, 724681902632074), (false, 791107528311611), (false, 854002502221326), (false, 784184963532003), (false, 395532051049004), (false, 534602043224015), (true, 95081117862469), (true, 214291541142520), (false, 403355682958317), (true, 492056421918425), (false, 581189003538300), (true, 245995164280386), (false, 99470193797153), (true, 488850901615716), (false, 341559416918964), (true, 65074848724711), (false, 329455870008101), (true, 126754434279615), (true, 894854450684695), (true, 829014235345571), (false, 811319648437408), (false, 465026730827716), (true, 232708174598920), (false, 485073583318869), (false, 30586700509892), (true, 652995312665048), (false, 47276068525071), (true, 95464625876485), (false, 217042357245777), (false, 764242552838035), (true, 878526055270749), (true, 420201081851813), (true, 877372368651048), (false, 332000421485404), (true, 41353151996110), (false, 675263376473537), (true, 600592035544443), (true, 923047170746838), (false, 1)]
  exact chain_sound 923047170746839 3 0 1 steps (by simp) (by decide)

private theorem power923047170746839_2 : (3 : ZMod 923047170746839) ^ 461523585373419 = (923047170746838 : ℕ) := by
  let steps : List (Bool × ℕ) := [(true, 3), (true, 27), (false, 729), (true, 1594323), (false, 2541865828329), (false, 149061393851114), (false, 157101692032491), (true, 32593958137189), (true, 722383494938010), (true, 823758561797141), (true, 158685816205087), (false, 724681902632074), (false, 791107528311611), (false, 854002502221326), (false, 784184963532003), (false, 395532051049004), (false, 534602043224015), (true, 95081117862469), (true, 214291541142520), (false, 403355682958317), (true, 492056421918425), (false, 581189003538300), (true, 245995164280386), (false, 99470193797153), (true, 488850901615716), (false, 341559416918964), (true, 65074848724711), (false, 329455870008101), (true, 126754434279615), (true, 894854450684695), (true, 829014235345571), (false, 811319648437408), (false, 465026730827716), (true, 232708174598920), (false, 485073583318869), (false, 30586700509892), (true, 652995312665048), (false, 47276068525071), (true, 95464625876485), (false, 217042357245777), (false, 764242552838035), (true, 878526055270749), (true, 420201081851813), (true, 877372368651048), (false, 332000421485404), (true, 41353151996110), (false, 675263376473537), (true, 600592035544443), (true, 923047170746838)]
  exact chain_sound 923047170746839 3 0 1 steps (by simp) (by decide)

private theorem power923047170746839_3 : (3 : ZMod 923047170746839) ^ 307682390248946 = (900888053316664 : ℕ) := by
  let steps : List (Bool × ℕ) := [(true, 3), (false, 9), (false, 81), (false, 6561), (true, 129140163), (false, 62332626223467), (true, 865232054942817), (true, 145603781509079), (true, 256423209490188), (true, 346516800334119), (true, 84097128461030), (false, 392493318945093), (true, 306947101762351), (false, 707641148181186), (true, 611800672051227), (false, 559345041472096), (true, 34543527162387), (true, 142330046707540), (true, 685598545136066), (true, 359943434472384), (false, 41838138812490), (false, 94111167461708), (false, 540357456160630), (true, 90664133189968), (true, 85863740381600), (true, 347366598772009), (false, 698316206974044), (false, 431255547098597), (true, 576985769473542), (false, 245071220650679), (false, 483288518637202), (true, 643396748812797), (true, 231485035603275), (false, 110635107719073), (false, 539355324529748), (false, 913489552243880), (false, 581822028683020), (true, 672563942221316), (true, 385578756292821), (false, 504020217245986), (true, 415997258557449), (true, 744690994392743), (true, 241742219264961), (true, 764123566360464), (true, 796241424609455), (false, 461461260163538), (false, 300296017772222), (true, 900888053316665), (false, 900888053316664)]
  exact chain_sound 923047170746839 3 0 1 steps (by simp) (by decide)

private theorem power923047170746839_153841195124473 : (3 : ZMod 923047170746839) ^ 6 = (729 : ℕ) := by
  let steps : List (Bool × ℕ) := [(true, 3), (true, 27), (false, 729)]
  exact chain_sound 923047170746839 3 0 1 steps (by simp) (by decide)

theorem prime923047170746839 : Nat.Prime 923047170746839 := by
  apply lucas_primality 923047170746839 (3 : ZMod 923047170746839) power923047170746839_1
  intro q hq hd
  change q ∣ (2 * (3 * 153841195124473)) at hd
  simp only [hq.dvd_mul, Nat.prime_dvd_prime_iff_eq hq prime2, Nat.prime_dvd_prime_iff_eq hq prime3, Nat.prime_dvd_prime_iff_eq hq prime153841195124473] at hd
  rcases hd with h | h | h
  · subst q
    change (3 : ZMod 923047170746839) ^ 461523585373419 ≠ 1
    rw [power923047170746839_2]
    decide
  · subst q
    change (3 : ZMod 923047170746839) ^ 307682390248946 ≠ 1
    rw [power923047170746839_3]
    decide
  · subst q
    change (3 : ZMod 923047170746839) ^ 6 ≠ 1
    rw [power923047170746839_153841195124473]
    decide

private theorem power923076175883639_1 : (7 : ZMod 923076175883639) ^ 923076175883638 = (1 : ℕ) := by
  let steps : List (Bool × ℕ) := [(true, 7), (true, 343), (false, 117649), (true, 96889010407), (false, 551822191843507), (false, 458774794241201), (false, 361875970936310), (true, 441966993403147), (true, 169162324035529), (true, 389154326455382), (true, 657358987758947), (false, 69042653296899), (false, 543373285322595), (false, 265989185194116), (true, 389493166404653), (false, 607743173115298), (false, 675051593598103), (false, 314029887047059), (false, 276052297128411), (true, 873215327873419), (true, 838777066586136), (false, 677124877198153), (true, 191580083021677), (false, 467071410196154), (true, 804804416785546), (true, 468591724510646), (true, 227224533275743), (false, 59692478721884), (false, 148344778221392), (true, 450589488933230), (false, 720768447486062), (false, 232523037242457), (false, 834548400636770), (false, 783337798491870), (false, 316251701719876), (true, 212724203027189), (true, 817833825670202), (false, 874872639642489), (true, 693252922846539), (true, 598753831907661), (false, 104754551192637), (true, 849169387729470), (false, 674531540738448), (true, 254973135590702), (true, 34770470683004), (true, 595318412631084), (false, 51098873926248), (true, 582832300753030), (true, 923076175883638), (false, 1)]
  exact chain_sound 923076175883639 7 0 1 steps (by simp) (by decide)

private theorem power923076175883639_2 : (7 : ZMod 923076175883639) ^ 461538087941819 = (923076175883638 : ℕ) := by
  let steps : List (Bool × ℕ) := [(true, 7), (true, 343), (false, 117649), (true, 96889010407), (false, 551822191843507), (false, 458774794241201), (false, 361875970936310), (true, 441966993403147), (true, 169162324035529), (true, 389154326455382), (true, 657358987758947), (false, 69042653296899), (false, 543373285322595), (false, 265989185194116), (true, 389493166404653), (false, 607743173115298), (false, 675051593598103), (false, 314029887047059), (false, 276052297128411), (true, 873215327873419), (true, 838777066586136), (false, 677124877198153), (true, 191580083021677), (false, 467071410196154), (true, 804804416785546), (true, 468591724510646), (true, 227224533275743), (false, 59692478721884), (false, 148344778221392), (true, 450589488933230), (false, 720768447486062), (false, 232523037242457), (false, 834548400636770), (false, 783337798491870), (false, 316251701719876), (true, 212724203027189), (true, 817833825670202), (false, 874872639642489), (true, 693252922846539), (true, 598753831907661), (false, 104754551192637), (true, 849169387729470), (false, 674531540738448), (true, 254973135590702), (true, 34770470683004), (true, 595318412631084), (false, 51098873926248), (true, 582832300753030), (true, 923076175883638)]
  exact chain_sound 923076175883639 7 0 1 steps (by simp) (by decide)

private theorem power923076175883639_7 : (7 : ZMod 923076175883639) ^ 131868025126234 = (706324043794926 : ℕ) := by
  let steps : List (Bool × ℕ) := [(true, 7), (true, 343), (true, 823543), (false, 678223072849), (true, 44395746176906), (true, 153127552650609), (true, 311933940789361), (true, 87754090206166), (true, 17120688856002), (true, 850733361095393), (false, 504698471510959), (true, 654671952804258), (true, 770542443373307), (true, 38006772447448), (false, 454994444884575), (true, 755578625921126), (true, 691473521666807), (true, 178925571505486), (false, 377761845292355), (true, 455739950870553), (false, 325838273121541), (true, 399041184941563), (false, 267526324394874), (true, 451401025702542), (true, 414073538492022), (false, 571390149047368), (false, 838741390561664), (true, 860510507703524), (false, 906779964612535), (true, 278434359360166), (true, 134382573420685), (false, 76014450057806), (true, 351292094524214), (true, 138441025608566), (true, 448763601636249), (true, 96637501828481), (true, 345244665627678), (false, 272789316414428), (true, 32537878849475), (false, 824488032443411), (true, 363372179245509), (false, 503039812815705), (true, 746100262184555), (true, 365196803145178), (false, 654950370501654), (true, 314317354395248), (false, 706324043794926)]
  exact chain_sound 923076175883639 7 0 1 steps (by simp) (by decide)

private theorem power923076175883639_53 : (7 : ZMod 923076175883639) ^ 17416531620446 = (885027123981860 : ℕ) := by
  let steps : List (Bool × ℕ) := [(true, 7), (true, 343), (true, 823543), (true, 4747561509943), (true, 329239210901116), (true, 274935912423887), (false, 759803427759601), (true, 743818107980512), (false, 450075435258551), (true, 329854330834316), (true, 43682044957086), (true, 153129734088555), (false, 20810568622064), (false, 864013449998854), (false, 663165780185506), (true, 244267703367210), (true, 477874704204126), (false, 395901689423471), (true, 352074270124183), (false, 861401008394685), (false, 544469421034071), (false, 554529976021654), (true, 772651455569442), (false, 918213477409146), (true, 605710800378185), (true, 347834322724783), (true, 479899729855979), (false, 802966243958387), (false, 869881101563626), (false, 772741564735133), (true, 773029507056264), (true, 647219616415992), (false, 538043093531592), (false, 626974122493472), (true, 542462716729151), (false, 592881302459537), (false, 871122307937833), (true, 690298130389943), (false, 589506023695347), (true, 185873223911090), (true, 6549674162757), (true, 376703036910593), (true, 8999945498076), (false, 885027123981860)]
  exact chain_sound 923076175883639 7 0 1 steps (by simp) (by decide)

private theorem power923076175883639_59 : (7 : ZMod 923076175883639) ^ 15645358913282 = (421104074938433 : ℕ) := by
  let steps : List (Bool × ℕ) := [(true, 7), (true, 343), (true, 823543), (false, 678223072849), (false, 270078299706312), (false, 288403143942274), (true, 226760418644900), (true, 237364251840419), (true, 617651512923787), (false, 686876682444368), (true, 516071363966962), (false, 347057916840165), (true, 205072087733042), (false, 428081776934442), (true, 669998773886915), (true, 144366423497120), (true, 849080354852885), (false, 732031427891863), (false, 387077219371603), (false, 677524031217978), (false, 510803117647635), (false, 653483686093648), (false, 54023811949474), (false, 72197047664044), (true, 853766906082768), (true, 668815637812559), (true, 404936764383334), (true, 687629961291311), (false, 526028902190457), (true, 647031780354837), (true, 320461906409190), (true, 678956482983604), (false, 367816944468467), (true, 785751643319392), (true, 709635067968567), (true, 910378438475482), (false, 882049806998729), (false, 327433234424708), (false, 851973134187236), (false, 759232027427051), (false, 325115015408638), (false, 115320918611778), (true, 601511679734805), (false, 421104074938433)]
  exact chain_sound 923076175883639 7 0 1 steps (by simp) (by decide)

private theorem power923076175883639_163 : (7 : ZMod 923076175883639) ^ 5663044023826 = (428544882410632 : ℕ) := by
  let steps : List (Bool × ℕ) := [(true, 7), (false, 49), (true, 16807), (false, 282475249), (false, 407715171619047), (true, 284277959731254), (false, 509150859072310), (false, 408623939851530), (true, 489183040762164), (true, 553643736877030), (false, 607863012953236), (true, 827338632387953), (false, 349020348899560), (false, 758932726803733), (false, 825267630860082), (false, 771326774066820), (true, 106198871326966), (true, 426221287267101), (true, 215591887260692), (true, 861332829710994), (false, 918489139304480), (true, 507759628825138), (true, 379243267395385), (true, 25444560082653), (false, 309811927307629), (true, 114387465739315), (false, 413089537875491), (false, 887837466375701), (false, 712836997990934), (true, 42771951173194), (true, 273701891880194), (false, 677822752396909), (true, 38331236823674), (true, 96720214628098), (false, 886161800842562), (false, 780175214398391), (false, 175418290246182), (false, 763253692065510), (true, 16467026460278), (false, 616777057724884), (false, 594114333068989), (true, 518421169598322), (false, 428544882410632)]
  exact chain_sound 923076175883639 7 0 1 steps (by simp) (by decide)

private theorem power923076175883639_2251 : (7 : ZMod 923076175883639) ^ 410073823138 = (840276552681882 : ℕ) := by
  let steps : List (Bool × ℕ) := [(true, 7), (false, 49), (true, 16807), (true, 1977326743), (true, 461801306903632), (true, 121679806293598), (true, 501508720804859), (false, 97374314557996), (true, 314420672888847), (true, 535860055283917), (true, 147832244577105), (true, 773972471134211), (false, 280252608790776), (true, 361126396224465), (false, 526908948084672), (false, 25950732060805), (true, 64655705304481), (false, 15064877349210), (false, 895902945221551), (true, 798110392421921), (true, 531692755180647), (false, 11112286526779), (true, 792696794634188), (true, 51004527011593), (true, 594831232705048), (true, 535803021260998), (true, 650285133343965), (false, 211401668509067), (true, 245510533789395), (true, 127656625747091), (true, 906325781463418), (true, 758306626372057), (false, 683766203736051), (true, 678471331033858), (false, 117923754837981), (false, 97664723220631), (false, 523930433748288), (true, 701676339431993), (false, 840276552681882)]
  exact chain_sound 923076175883639 7 0 1 steps (by simp) (by decide)

private theorem power923076175883639_57467 : (7 : ZMod 923076175883639) ^ 16062717314 = (543879563586263 : ℕ) := by
  let steps : List (Bool × ℕ) := [(true, 7), (true, 343), (true, 823543), (false, 678223072849), (true, 44395746176906), (true, 153127552650609), (true, 311933940789361), (true, 87754090206166), (false, 398049888072417), (true, 827408345389630), (false, 819099105832429), (true, 372990203612458), (true, 58838653951250), (false, 496261746108956), (true, 577826141532363), (false, 611446047334573), (false, 142531472105649), (true, 232880428273281), (true, 346842304443771), (false, 179127915144011), (false, 239223198313234), (true, 571239289275486), (true, 776599329902235), (true, 396134843531306), (false, 476772561478403), (true, 722626469365867), (true, 158187441213561), (false, 16105601319875), (false, 304195017304959), (false, 522350100859866), (false, 284725402871119), (false, 105848172066648), (true, 256730133578313), (false, 543879563586263)]
  exact chain_sound 923076175883639 7 0 1 steps (by simp) (by decide)

theorem prime923076175883639 : Nat.Prime 923076175883639 := by
  apply lucas_primality 923076175883639 (7 : ZMod 923076175883639) power923076175883639_1
  intro q hq hd
  change q ∣ (2 * (7 * (53 * (59 * (163 * (2251 * 57467)))))) at hd
  simp only [hq.dvd_mul, Nat.prime_dvd_prime_iff_eq hq prime2, Nat.prime_dvd_prime_iff_eq hq prime7, Nat.prime_dvd_prime_iff_eq hq prime53, Nat.prime_dvd_prime_iff_eq hq prime59, Nat.prime_dvd_prime_iff_eq hq prime163, Nat.prime_dvd_prime_iff_eq hq prime2251, Nat.prime_dvd_prime_iff_eq hq prime57467] at hd
  rcases hd with h | h | h | h | h | h | h
  · subst q
    change (7 : ZMod 923076175883639) ^ 461538087941819 ≠ 1
    rw [power923076175883639_2]
    decide
  · subst q
    change (7 : ZMod 923076175883639) ^ 131868025126234 ≠ 1
    rw [power923076175883639_7]
    decide
  · subst q
    change (7 : ZMod 923076175883639) ^ 17416531620446 ≠ 1
    rw [power923076175883639_53]
    decide
  · subst q
    change (7 : ZMod 923076175883639) ^ 15645358913282 ≠ 1
    rw [power923076175883639_59]
    decide
  · subst q
    change (7 : ZMod 923076175883639) ^ 5663044023826 ≠ 1
    rw [power923076175883639_163]
    decide
  · subst q
    change (7 : ZMod 923076175883639) ^ 410073823138 ≠ 1
    rw [power923076175883639_2251]
    decide
  · subst q
    change (7 : ZMod 923076175883639) ^ 16062717314 ≠ 1
    rw [power923076175883639_57467]
    decide

private theorem power923076444540791_1 : (7 : ZMod 923076444540791) ^ 923076444540790 = (1 : ℕ) := by
  let steps : List (Bool × ℕ) := [(true, 7), (true, 343), (false, 117649), (true, 96889010407), (false, 588867931513624), (false, 800581714389396), (false, 491340364899508), (true, 859894421702310), (true, 578449918947999), (true, 418365096134755), (true, 818643933773354), (false, 130088646870552), (false, 862970689980327), (false, 305174952704647), (true, 603052708422996), (false, 676050520409577), (false, 580309716772770), (false, 367865453472465), (false, 680549673898270), (true, 598372734626399), (true, 644906288080292), (true, 827766137426644), (true, 129572366069391), (false, 663063132413143), (true, 913243330153818), (true, 150767054220824), (true, 317735043496600), (false, 908129373547365), (false, 37106877929940), (true, 818726401209426), (false, 794634799817326), (false, 122098048027344), (true, 721655235842995), (true, 466989200722711), (true, 389833542288762), (true, 32452014700932), (false, 349869845157883), (false, 587205595182381), (true, 515663081386457), (true, 495900499412881), (true, 208945650809339), (true, 544527288464668), (false, 667247887540830), (true, 821306260607445), (true, 270896122725867), (true, 55087125858448), (false, 424419503217774), (true, 389346454006162), (true, 923076444540790), (false, 1)]
  exact chain_sound 923076444540791 7 0 1 steps (by simp) (by decide)

private theorem power923076444540791_2 : (7 : ZMod 923076444540791) ^ 461538222270395 = (923076444540790 : ℕ) := by
  let steps : List (Bool × ℕ) := [(true, 7), (true, 343), (false, 117649), (true, 96889010407), (false, 588867931513624), (false, 800581714389396), (false, 491340364899508), (true, 859894421702310), (true, 578449918947999), (true, 418365096134755), (true, 818643933773354), (false, 130088646870552), (false, 862970689980327), (false, 305174952704647), (true, 603052708422996), (false, 676050520409577), (false, 580309716772770), (false, 367865453472465), (false, 680549673898270), (true, 598372734626399), (true, 644906288080292), (true, 827766137426644), (true, 129572366069391), (false, 663063132413143), (true, 913243330153818), (true, 150767054220824), (true, 317735043496600), (false, 908129373547365), (false, 37106877929940), (true, 818726401209426), (false, 794634799817326), (false, 122098048027344), (true, 721655235842995), (true, 466989200722711), (true, 389833542288762), (true, 32452014700932), (false, 349869845157883), (false, 587205595182381), (true, 515663081386457), (true, 495900499412881), (true, 208945650809339), (true, 544527288464668), (false, 667247887540830), (true, 821306260607445), (true, 270896122725867), (true, 55087125858448), (false, 424419503217774), (true, 389346454006162), (true, 923076444540790)]
  exact chain_sound 923076444540791 7 0 1 steps (by simp) (by decide)

private theorem power923076444540791_5 : (7 : ZMod 923076444540791) ^ 184615288908158 = (391552011567028 : ℕ) := by
  let steps : List (Bool × ℕ) := [(true, 7), (false, 49), (true, 16807), (false, 282475249), (false, 407692067103975), (true, 275504520204956), (true, 245539645698320), (true, 760144656983192), (true, 418332363667352), (true, 82593284202843), (true, 264377141992747), (false, 521138131921362), (true, 220331177358859), (false, 165053746061857), (false, 536807650170229), (false, 920937243229736), (false, 39798492741085), (false, 240237734191317), (false, 359776482811325), (true, 893954205134996), (true, 663686646486006), (false, 692392407231704), (false, 621944316210066), (false, 432701329792253), (true, 279020242497316), (false, 507714308355629), (true, 262071873360985), (true, 272886891219238), (false, 796233207796773), (true, 797197029790747), (true, 261100466658275), (true, 181569929823142), (false, 723535568625438), (false, 823234616217419), (true, 22759541456519), (false, 591110545852473), (true, 757588485540742), (false, 755739555079896), (false, 556655746638882), (true, 658507291409309), (false, 392168528353686), (true, 61570600358324), (true, 701575934936266), (true, 100484620167211), (true, 868744773452976), (true, 415602254347762), (true, 43304004016536), (false, 391552011567028)]
  exact chain_sound 923076444540791 7 0 1 steps (by simp) (by decide)

private theorem power923076444540791_92307644454079 : (7 : ZMod 923076444540791) ^ 10 = (282475249 : ℕ) := by
  let steps : List (Bool × ℕ) := [(true, 7), (false, 49), (true, 16807), (false, 282475249)]
  exact chain_sound 923076444540791 7 0 1 steps (by simp) (by decide)

theorem prime923076444540791 : Nat.Prime 923076444540791 := by
  apply lucas_primality 923076444540791 (7 : ZMod 923076444540791) power923076444540791_1
  intro q hq hd
  change q ∣ (2 * (5 * 92307644454079)) at hd
  simp only [hq.dvd_mul, Nat.prime_dvd_prime_iff_eq hq prime2, Nat.prime_dvd_prime_iff_eq hq prime5, Nat.prime_dvd_prime_iff_eq hq prime92307644454079] at hd
  rcases hd with h | h | h
  · subst q
    change (7 : ZMod 923076444540791) ^ 461538222270395 ≠ 1
    rw [power923076444540791_2]
    decide
  · subst q
    change (7 : ZMod 923076444540791) ^ 184615288908158 ≠ 1
    rw [power923076444540791_5]
    decide
  · subst q
    change (7 : ZMod 923076444540791) ^ 10 ≠ 1
    rw [power923076444540791_92307644454079]
    decide

theorem count_ge : 3 ≤ a 923076444540835 := by
  let hits : Finset (ℕ × ℕ × ℕ) := {(923076444540791, 3, 5), (923076175883639, 42, 13), (923047170746839, 48, 21)}
  have hc : hits.card = 3 := by decide
  have h : hits.card ≤ a 923076444540835 := by
    apply count_ge_witnesses 923076444540835 hits
    intro x hx
    simp only [hits, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · refine ⟨prime923076444540791, ⟨461538222270395, by decide⟩, by decide, by decide,
        by decide, by decide, ?_⟩
      change 923076444540791 + Nat.fib 3 + catalan 5 = 923076444540835
      rw [← Nat.fastFib_eq, ← catalanValue_eq]
      decide
    · refine ⟨prime923076175883639, ⟨461538087941819, by decide⟩, by decide, by decide,
        by decide, by decide, ?_⟩
      change 923076175883639 + Nat.fib 42 + catalan 13 = 923076444540835
      rw [← Nat.fastFib_eq, ← catalanValue_eq]
      decide
    · refine ⟨prime923047170746839, ⟨461523585373419, by decide⟩, by decide, by decide,
        by decide, by decide, ?_⟩
      change 923047170746839 + Nat.fib 48 + catalan 21 = 923076444540835
      rw [← Nat.fastFib_eq, ← catalanValue_eq]
      decide
  exact hc.symm.le.trans h

theorem count_eq : a 923076444540835 = 3 :=
  le_antisymm HouZengUpperN923076444540835.count_le count_ge

end HouZengExactN923076444540835
