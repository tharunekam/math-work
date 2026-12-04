import FourUpper
import PrattSteps

namespace HouZengFour

open HouZengCertificate HouZengPratt OMA.S_oeis_a154404

set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

private theorem prime2 : Nat.Prime 2 := by norm_num
private theorem prime3 : Nat.Prime 3 := by norm_num
private theorem prime5 : Nat.Prime 5 := by norm_num
private theorem prime7 : Nat.Prime 7 := by norm_num
private theorem prime11 : Nat.Prime 11 := by norm_num
private theorem prime13 : Nat.Prime 13 := by norm_num
private theorem prime29 : Nat.Prime 29 := by norm_num
private theorem prime151 : Nat.Prime 151 := by norm_num
private theorem prime227 : Nat.Prime 227 := by norm_num
private theorem prime263 : Nat.Prime 263 := by norm_num
private theorem prime431 : Nat.Prime 431 := by norm_num
private theorem prime433 : Nat.Prime 433 := by norm_num
private theorem prime503 : Nat.Prime 503 := by norm_num
private theorem prime769 : Nat.Prime 769 := by norm_num
private theorem prime5623 : Nat.Prime 5623 := by norm_num
private theorem prime7159 : Nat.Prime 7159 := by norm_num
private theorem prime39521 : Nat.Prime 39521 := by norm_num
private theorem power51721_1 : (7 : ZMod 51721) ^ 51720 = (1 : ℕ) := by
  let steps : List (Bool × ℕ) := [(true, 7), (true, 343), (false, 14207), (false, 23507), (true, 46637), (false, 38277), (true, 40571), (false, 36937), (false, 45431), (false, 49256), (false, 24868), (false, 41148), (true, 31294), (false, 29022), (false, 51720), (false, 1)]
  exact chain_sound 51721 7 0 1 steps (by simp) (by decide)

private theorem power51721_2 : (7 : ZMod 51721) ^ 25860 = (51720 : ℕ) := by
  let steps : List (Bool × ℕ) := [(true, 7), (true, 343), (false, 14207), (false, 23507), (true, 46637), (false, 38277), (true, 40571), (false, 36937), (false, 45431), (false, 49256), (false, 24868), (false, 41148), (true, 31294), (false, 29022), (false, 51720)]
  exact chain_sound 51721 7 0 1 steps (by simp) (by decide)

private theorem power51721_3 : (7 : ZMod 51721) ^ 17240 = (42037 : ℕ) := by
  let steps : List (Bool × ℕ) := [(true, 7), (false, 49), (false, 2401), (false, 23770), (false, 12696), (true, 25297), (true, 11653), (false, 24784), (true, 4699), (false, 47455), (true, 2469), (true, 1902), (false, 48855), (false, 42038), (false, 42037)]
  exact chain_sound 51721 7 0 1 steps (by simp) (by decide)

private theorem power51721_5 : (7 : ZMod 51721) ^ 10344 = (34615 : ℕ) := by
  let steps : List (Bool × ℕ) := [(true, 7), (false, 49), (true, 16807), (false, 26868), (false, 19427), (false, 192), (false, 36864), (true, 51710), (true, 847), (false, 45036), (true, 15967), (false, 12280), (false, 31685), (false, 34615)]
  exact chain_sound 51721 7 0 1 steps (by simp) (by decide)

private theorem power51721_431 : (7 : ZMod 51721) ^ 120 = (43832 : ℕ) := by
  let steps : List (Bool × ℕ) := [(true, 7), (true, 343), (true, 47728), (true, 46146), (false, 48025), (false, 6072), (false, 43832)]
  exact chain_sound 51721 7 0 1 steps (by simp) (by decide)

theorem prime51721 : Nat.Prime 51721 := by
  apply lucas_primality 51721 (7 : ZMod 51721) power51721_1
  intro q hq hd
  change q ∣ (2 * (2 * (2 * (3 * (5 * 431))))) at hd
  simp only [hq.dvd_mul, Nat.prime_dvd_prime_iff_eq hq prime2, Nat.prime_dvd_prime_iff_eq hq prime3, Nat.prime_dvd_prime_iff_eq hq prime5, Nat.prime_dvd_prime_iff_eq hq prime431] at hd
  rcases hd with h | h | h | h | h | h
  · subst q
    change (7 : ZMod 51721) ^ 25860 ≠ 1
    rw [power51721_2]
    decide
  · subst q
    change (7 : ZMod 51721) ^ 25860 ≠ 1
    rw [power51721_2]
    decide
  · subst q
    change (7 : ZMod 51721) ^ 25860 ≠ 1
    rw [power51721_2]
    decide
  · subst q
    change (7 : ZMod 51721) ^ 17240 ≠ 1
    rw [power51721_3]
    decide
  · subst q
    change (7 : ZMod 51721) ^ 10344 ≠ 1
    rw [power51721_5]
    decide
  · subst q
    change (7 : ZMod 51721) ^ 120 ≠ 1
    rw [power51721_431]
    decide

private theorem power79043_1 : (2 : ZMod 79043) ^ 79042 = (1 : ℕ) := by
  let steps : List (Bool × ℕ) := [(true, 2), (false, 4), (false, 16), (true, 512), (true, 50030), (false, 25262), (true, 29967), (false, 13566), (false, 24252), (true, 1082), (true, 49201), (false, 46526), (false, 76121), (false, 1440), (false, 18482), (true, 79042), (false, 1)]
  exact chain_sound 79043 2 0 1 steps (by simp) (by decide)

private theorem power79043_2 : (2 : ZMod 79043) ^ 39521 = (79042 : ℕ) := by
  let steps : List (Bool × ℕ) := [(true, 2), (false, 4), (false, 16), (true, 512), (true, 50030), (false, 25262), (true, 29967), (false, 13566), (false, 24252), (true, 1082), (true, 49201), (false, 46526), (false, 76121), (false, 1440), (false, 18482), (true, 79042)]
  exact chain_sound 79043 2 0 1 steps (by simp) (by decide)

private theorem power79043_39521 : (2 : ZMod 79043) ^ 2 = (4 : ℕ) := by
  let steps : List (Bool × ℕ) := [(true, 2), (false, 4)]
  exact chain_sound 79043 2 0 1 steps (by simp) (by decide)

theorem prime79043 : Nat.Prime 79043 := by
  apply lucas_primality 79043 (2 : ZMod 79043) power79043_1
  intro q hq hd
  change q ∣ (2 * 39521) at hd
  simp only [hq.dvd_mul, Nat.prime_dvd_prime_iff_eq hq prime2, Nat.prime_dvd_prime_iff_eq hq prime39521] at hd
  rcases hd with h | h
  · subst q
    change (2 : ZMod 79043) ^ 39521 ≠ 1
    rw [power79043_2]
    decide
  · subst q
    change (2 : ZMod 79043) ^ 2 ≠ 1
    rw [power79043_39521]
    decide

private theorem power196583_1 : (5 : ZMod 196583) ^ 196582 = (1 : ℕ) := by
  let steps : List (Bool × ℕ) := [(true, 5), (false, 25), (true, 3125), (true, 75541), (true, 156785), (true, 57865), (true, 193096), (true, 51698), (true, 96846), (true, 77598), (true, 168404), (true, 89937), (true, 102672), (false, 169375), (false, 140269), (true, 144783), (true, 196582), (false, 1)]
  exact chain_sound 196583 5 0 1 steps (by simp) (by decide)

private theorem power196583_2 : (5 : ZMod 196583) ^ 98291 = (196582 : ℕ) := by
  let steps : List (Bool × ℕ) := [(true, 5), (false, 25), (true, 3125), (true, 75541), (true, 156785), (true, 57865), (true, 193096), (true, 51698), (true, 96846), (true, 77598), (true, 168404), (true, 89937), (true, 102672), (false, 169375), (false, 140269), (true, 144783), (true, 196582)]
  exact chain_sound 196583 5 0 1 steps (by simp) (by decide)

private theorem power196583_227 : (5 : ZMod 196583) ^ 866 = (102492 : ℕ) := by
  let steps : List (Bool × ℕ) := [(true, 5), (true, 125), (false, 15625), (true, 119278), (true, 92291), (false, 80457), (false, 47242), (false, 196348), (true, 79542), (false, 102492)]
  exact chain_sound 196583 5 0 1 steps (by simp) (by decide)

private theorem power196583_433 : (5 : ZMod 196583) ^ 454 = (187261 : ℕ) := by
  let steps : List (Bool × ℕ) := [(true, 5), (true, 125), (true, 78125), (false, 6641), (false, 68289), (false, 45595), (true, 194000), (true, 136918), (false, 187261)]
  exact chain_sound 196583 5 0 1 steps (by simp) (by decide)

theorem prime196583 : Nat.Prime 196583 := by
  apply lucas_primality 196583 (5 : ZMod 196583) power196583_1
  intro q hq hd
  change q ∣ (2 * (227 * 433)) at hd
  simp only [hq.dvd_mul, Nat.prime_dvd_prime_iff_eq hq prime2, Nat.prime_dvd_prime_iff_eq hq prime227, Nat.prime_dvd_prime_iff_eq hq prime433] at hd
  rcases hd with h | h | h
  · subst q
    change (5 : ZMod 196583) ^ 98291 ≠ 1
    rw [power196583_2]
    decide
  · subst q
    change (5 : ZMod 196583) ^ 866 ≠ 1
    rw [power196583_227]
    decide
  · subst q
    change (5 : ZMod 196583) ^ 454 ≠ 1
    rw [power196583_433]
    decide

private theorem power659569_1 : (19 : ZMod 659569) ^ 659568 = (1 : ℕ) := by
  let steps : List (Bool × ℕ) := [(true, 19), (false, 361), (true, 497392), (false, 405885), (false, 105388), (false, 148153), (false, 174227), (true, 301519), (false, 35539), (false, 605455), (false, 498205), (false, 535083), (false, 190541), (true, 23151), (true, 321428), (true, 562386), (false, 166978), (false, 351716), (false, 659568), (false, 1)]
  exact chain_sound 659569 19 0 1 steps (by simp) (by decide)

private theorem power659569_2 : (19 : ZMod 659569) ^ 329784 = (659568 : ℕ) := by
  let steps : List (Bool × ℕ) := [(true, 19), (false, 361), (true, 497392), (false, 405885), (false, 105388), (false, 148153), (false, 174227), (true, 301519), (false, 35539), (false, 605455), (false, 498205), (false, 535083), (false, 190541), (true, 23151), (true, 321428), (true, 562386), (false, 166978), (false, 351716), (false, 659568)]
  exact chain_sound 659569 19 0 1 steps (by simp) (by decide)

private theorem power659569_3 : (19 : ZMod 659569) ^ 219856 = (490755 : ℕ) := by
  let steps : List (Bool × ℕ) := [(true, 19), (true, 6859), (false, 216482), (true, 584035), (false, 113306), (true, 318521), (true, 561979), (false, 291309), (true, 422361), (false, 463443), (true, 63935), (true, 431387), (false, 648264), (true, 383986), (false, 576953), (false, 183444), (false, 490756), (false, 490755)]
  exact chain_sound 659569 19 0 1 steps (by simp) (by decide)

private theorem power659569_7 : (19 : ZMod 659569) ^ 94224 = (320456 : ℕ) := by
  let steps : List (Bool × ℕ) := [(true, 19), (false, 361), (true, 497392), (true, 456556), (true, 628237), (false, 255552), (false, 259738), (false, 473048), (false, 456967), (false, 612827), (false, 322036), (false, 513150), (true, 601191), (false, 657430), (false, 617907), (false, 396205), (false, 320456)]
  exact chain_sound 659569 19 0 1 steps (by simp) (by decide)

private theorem power659569_13 : (19 : ZMod 659569) ^ 50736 = (371316 : ℕ) := by
  let steps : List (Bool × ℕ) := [(true, 19), (true, 6859), (false, 216482), (false, 100167), (false, 64261), (true, 356335), (true, 608733), (false, 107554), (false, 341794), (false, 277156), (true, 554322), (true, 476530), (false, 468166), (false, 7873), (false, 644212), (false, 371316)]
  exact chain_sound 659569 19 0 1 steps (by simp) (by decide)

private theorem power659569_151 : (19 : ZMod 659569) ^ 4368 = (643235 : ℕ) := by
  let steps : List (Bool × ℕ) := [(true, 19), (false, 361), (false, 130321), (false, 320860), (true, 400911), (false, 579449), (false, 288892), (false, 24249), (true, 486297), (false, 264673), (false, 292577), (false, 457402), (false, 643235)]
  exact chain_sound 659569 19 0 1 steps (by simp) (by decide)

theorem prime659569 : Nat.Prime 659569 := by
  apply lucas_primality 659569 (19 : ZMod 659569) power659569_1
  intro q hq hd
  change q ∣ (2 * (2 * (2 * (2 * (3 * (7 * (13 * 151))))))) at hd
  simp only [hq.dvd_mul, Nat.prime_dvd_prime_iff_eq hq prime2, Nat.prime_dvd_prime_iff_eq hq prime3, Nat.prime_dvd_prime_iff_eq hq prime7, Nat.prime_dvd_prime_iff_eq hq prime13, Nat.prime_dvd_prime_iff_eq hq prime151] at hd
  rcases hd with h | h | h | h | h | h | h | h
  · subst q
    change (19 : ZMod 659569) ^ 329784 ≠ 1
    rw [power659569_2]
    decide
  · subst q
    change (19 : ZMod 659569) ^ 329784 ≠ 1
    rw [power659569_2]
    decide
  · subst q
    change (19 : ZMod 659569) ^ 329784 ≠ 1
    rw [power659569_2]
    decide
  · subst q
    change (19 : ZMod 659569) ^ 329784 ≠ 1
    rw [power659569_2]
    decide
  · subst q
    change (19 : ZMod 659569) ^ 219856 ≠ 1
    rw [power659569_3]
    decide
  · subst q
    change (19 : ZMod 659569) ^ 94224 ≠ 1
    rw [power659569_7]
    decide
  · subst q
    change (19 : ZMod 659569) ^ 50736 ≠ 1
    rw [power659569_13]
    decide
  · subst q
    change (19 : ZMod 659569) ^ 4368 ≠ 1
    rw [power659569_151]
    decide

private theorem power948517_1 : (2 : ZMod 948517) ^ 948516 = (1 : ℕ) := by
  let steps : List (Bool × ℕ) := [(true, 2), (true, 8), (true, 128), (false, 16384), (false, 5145), (true, 773615), (true, 175674), (true, 810328), (true, 362437), (false, 459639), (false, 76326), (true, 682241), (false, 313909), (false, 274702), (true, 43670), (false, 549730), (false, 814115), (true, 679712), (false, 948516), (false, 1)]
  exact chain_sound 948517 2 0 1 steps (by simp) (by decide)

private theorem power948517_2 : (2 : ZMod 948517) ^ 474258 = (948516 : ℕ) := by
  let steps : List (Bool × ℕ) := [(true, 2), (true, 8), (true, 128), (false, 16384), (false, 5145), (true, 773615), (true, 175674), (true, 810328), (true, 362437), (false, 459639), (false, 76326), (true, 682241), (false, 313909), (false, 274702), (true, 43670), (false, 549730), (false, 814115), (true, 679712), (false, 948516)]
  exact chain_sound 948517 2 0 1 steps (by simp) (by decide)

private theorem power948517_3 : (2 : ZMod 948517) ^ 316172 = (585057 : ℕ) := by
  let steps : List (Bool × ℕ) := [(true, 2), (false, 4), (false, 16), (true, 512), (true, 524288), (false, 525895), (true, 567949), (false, 96343), (false, 734804), (true, 511570), (true, 872928), (false, 779030), (false, 5824), (false, 720881), (false, 664786), (true, 542557), (true, 231251), (false, 585058), (false, 585057)]
  exact chain_sound 948517 2 0 1 steps (by simp) (by decide)

private theorem power948517_79043 : (2 : ZMod 948517) ^ 12 = (4096 : ℕ) := by
  let steps : List (Bool × ℕ) := [(true, 2), (true, 8), (false, 64), (false, 4096)]
  exact chain_sound 948517 2 0 1 steps (by simp) (by decide)

theorem prime948517 : Nat.Prime 948517 := by
  apply lucas_primality 948517 (2 : ZMod 948517) power948517_1
  intro q hq hd
  change q ∣ (2 * (2 * (3 * 79043))) at hd
  simp only [hq.dvd_mul, Nat.prime_dvd_prime_iff_eq hq prime2, Nat.prime_dvd_prime_iff_eq hq prime3, Nat.prime_dvd_prime_iff_eq hq prime79043] at hd
  rcases hd with h | h | h | h
  · subst q
    change (2 : ZMod 948517) ^ 474258 ≠ 1
    rw [power948517_2]
    decide
  · subst q
    change (2 : ZMod 948517) ^ 474258 ≠ 1
    rw [power948517_2]
    decide
  · subst q
    change (2 : ZMod 948517) ^ 316172 ≠ 1
    rw [power948517_3]
    decide
  · subst q
    change (2 : ZMod 948517) ^ 12 ≠ 1
    rw [power948517_79043]
    decide

private theorem power27205247_1 : (5 : ZMod 27205247) ^ 27205246 = (1 : ℕ) := by
  let steps : List (Bool × ℕ) := [(true, 5), (true, 125), (false, 15625), (false, 26498649), (true, 22998053), (true, 11158341), (true, 6058228), (true, 5717909), (true, 4993973), (false, 9063407), (false, 904300), (false, 23175674), (true, 7246648), (true, 26331557), (true, 19773623), (true, 3438694), (false, 19048568), (false, 1381649), (true, 26528031), (true, 4488897), (true, 21826890), (true, 25819903), (true, 859346), (true, 27205246), (false, 1)]
  exact chain_sound 27205247 5 0 1 steps (by simp) (by decide)

private theorem power27205247_2 : (5 : ZMod 27205247) ^ 13602623 = (27205246 : ℕ) := by
  let steps : List (Bool × ℕ) := [(true, 5), (true, 125), (false, 15625), (false, 26498649), (true, 22998053), (true, 11158341), (true, 6058228), (true, 5717909), (true, 4993973), (false, 9063407), (false, 904300), (false, 23175674), (true, 7246648), (true, 26331557), (true, 19773623), (true, 3438694), (false, 19048568), (false, 1381649), (true, 26528031), (true, 4488897), (true, 21826890), (true, 25819903), (true, 859346), (true, 27205246)]
  exact chain_sound 27205247 5 0 1 steps (by simp) (by decide)

private theorem power27205247_263 : (5 : ZMod 27205247) ^ 103442 = (2231806 : ℕ) := by
  let steps : List (Bool × ℕ) := [(true, 5), (true, 125), (false, 15625), (false, 26498649), (true, 22998053), (false, 13113767), (true, 1330539), (false, 6992490), (false, 14176880), (false, 22530217), (false, 26218510), (false, 1322286), (true, 12847506), (false, 14468245), (false, 20469700), (true, 18944611), (false, 2231806)]
  exact chain_sound 27205247 5 0 1 steps (by simp) (by decide)

private theorem power27205247_51721 : (5 : ZMod 27205247) ^ 526 = (10445740 : ℕ) := by
  let steps : List (Bool × ℕ) := [(true, 5), (false, 25), (false, 625), (false, 390625), (false, 20865449), (false, 6763004), (true, 503500), (true, 14381776), (true, 1663815), (false, 10445740)]
  exact chain_sound 27205247 5 0 1 steps (by simp) (by decide)

theorem prime27205247 : Nat.Prime 27205247 := by
  apply lucas_primality 27205247 (5 : ZMod 27205247) power27205247_1
  intro q hq hd
  change q ∣ (2 * (263 * 51721)) at hd
  simp only [hq.dvd_mul, Nat.prime_dvd_prime_iff_eq hq prime2, Nat.prime_dvd_prime_iff_eq hq prime263, Nat.prime_dvd_prime_iff_eq hq prime51721] at hd
  rcases hd with h | h | h
  · subst q
    change (5 : ZMod 27205247) ^ 13602623 ≠ 1
    rw [power27205247_2]
    decide
  · subst q
    change (5 : ZMod 27205247) ^ 103442 ≠ 1
    rw [power27205247_263]
    decide
  · subst q
    change (5 : ZMod 27205247) ^ 526 ≠ 1
    rw [power27205247_51721]
    decide

private theorem power754546937_1 : (3 : ZMod 754546937) ^ 754546936 = (1 : ℕ) := by
  let steps : List (Bool × ℕ) := [(true, 3), (false, 9), (true, 243), (true, 177147), (false, 444635192), (false, 43796369), (true, 725362359), (true, 658890153), (true, 443494254), (true, 329561049), (true, 412714376), (false, 422562835), (false, 90405953), (true, 39766595), (false, 343688614), (true, 686716848), (true, 293935029), (true, 356452788), (true, 6631877), (false, 6132336), (false, 434570690), (false, 307492099), (true, 330179517), (true, 47423617), (true, 355931648), (true, 483528977), (true, 448281221), (false, 29365729), (false, 754546936), (false, 1)]
  exact chain_sound 754546937 3 0 1 steps (by simp) (by decide)

private theorem power754546937_2 : (3 : ZMod 754546937) ^ 377273468 = (754546936 : ℕ) := by
  let steps : List (Bool × ℕ) := [(true, 3), (false, 9), (true, 243), (true, 177147), (false, 444635192), (false, 43796369), (true, 725362359), (true, 658890153), (true, 443494254), (true, 329561049), (true, 412714376), (false, 422562835), (false, 90405953), (true, 39766595), (false, 343688614), (true, 686716848), (true, 293935029), (true, 356452788), (true, 6631877), (false, 6132336), (false, 434570690), (false, 307492099), (true, 330179517), (true, 47423617), (true, 355931648), (true, 483528977), (true, 448281221), (false, 29365729), (false, 754546936)]
  exact chain_sound 754546937 3 0 1 steps (by simp) (by decide)

private theorem power754546937_11 : (3 : ZMod 754546937) ^ 68595176 = (199964968 : ℕ) := by
  let steps : List (Bool × ℕ) := [(true, 3), (false, 9), (false, 81), (false, 6561), (false, 43046721), (false, 48232556), (true, 244820254), (false, 719881448), (true, 445383897), (true, 20794597), (false, 260283386), (true, 337349246), (false, 676527122), (true, 510979058), (false, 433511017), (true, 204236373), (true, 2505281), (false, 111466995), (true, 662357548), (true, 12167488), (true, 365539618), (true, 374334867), (false, 154992040), (true, 753788155), (false, 30810593), (false, 157759697), (false, 199964968)]
  exact chain_sound 754546937 3 0 1 steps (by simp) (by decide)

private theorem power754546937_13 : (3 : ZMod 754546937) ^ 58042072 = (470369180 : ℕ) := by
  let steps : List (Bool × ℕ) := [(true, 3), (true, 27), (false, 729), (true, 1594323), (true, 146139665), (true, 143773009), (false, 596247741), (true, 401381197), (false, 152038098), (true, 303347262), (true, 617592713), (false, 375267443), (true, 607111622), (false, 593147534), (false, 108910769), (true, 108590550), (true, 554496385), (false, 18883702), (true, 292787615), (true, 487813376), (false, 491089593), (true, 460975331), (true, 261665832), (false, 24630664), (false, 289888030), (false, 470369180)]
  exact chain_sound 754546937 3 0 1 steps (by simp) (by decide)

private theorem power754546937_659569 : (3 : ZMod 754546937) ^ 1144 = (740099801 : ℕ) := by
  let steps : List (Bool × ℕ) := [(true, 3), (false, 9), (false, 81), (false, 6561), (true, 129140163), (true, 547732075), (true, 400888034), (true, 313075492), (false, 109894535), (false, 631985976), (false, 740099801)]
  exact chain_sound 754546937 3 0 1 steps (by simp) (by decide)

theorem prime754546937 : Nat.Prime 754546937 := by
  apply lucas_primality 754546937 (3 : ZMod 754546937) power754546937_1
  intro q hq hd
  change q ∣ (2 * (2 * (2 * (11 * (13 * 659569))))) at hd
  simp only [hq.dvd_mul, Nat.prime_dvd_prime_iff_eq hq prime2, Nat.prime_dvd_prime_iff_eq hq prime11, Nat.prime_dvd_prime_iff_eq hq prime13, Nat.prime_dvd_prime_iff_eq hq prime659569] at hd
  rcases hd with h | h | h | h | h | h
  · subst q
    change (3 : ZMod 754546937) ^ 377273468 ≠ 1
    rw [power754546937_2]
    decide
  · subst q
    change (3 : ZMod 754546937) ^ 377273468 ≠ 1
    rw [power754546937_2]
    decide
  · subst q
    change (3 : ZMod 754546937) ^ 377273468 ≠ 1
    rw [power754546937_2]
    decide
  · subst q
    change (3 : ZMod 754546937) ^ 68595176 ≠ 1
    rw [power754546937_11]
    decide
  · subst q
    change (3 : ZMod 754546937) ^ 58042072 ≠ 1
    rw [power754546937_13]
    decide
  · subst q
    change (3 : ZMod 754546937) ^ 1144 ≠ 1
    rw [power754546937_659569]
    decide

private theorem power28146753941_1 : (2 : ZMod 28146753941) ^ 28146753940 = (1 : ℕ) := by
  let steps : List (Bool × ℕ) := [(true, 2), (true, 8), (false, 64), (true, 8192), (false, 67108864), (false, 6409794732), (false, 10337009876), (true, 17342131784), (true, 6193191614), (false, 15819518428), (true, 25823073509), (true, 11435148018), (false, 20688403893), (true, 15961013928), (false, 8270630972), (true, 2196225184), (true, 14205998994), (false, 25303862459), (true, 4652629663), (false, 20419202321), (true, 18560840900), (true, 27305424030), (false, 15550548930), (false, 744722080), (false, 18630037740), (false, 461128002), (true, 9521979357), (true, 26198280997), (false, 26775429195), (false, 7554934869), (true, 19773057764), (false, 10490028785), (true, 7166696370), (false, 28146753940), (false, 1)]
  exact chain_sound 28146753941 2 0 1 steps (by simp) (by decide)

private theorem power28146753941_2 : (2 : ZMod 28146753941) ^ 14073376970 = (28146753940 : ℕ) := by
  let steps : List (Bool × ℕ) := [(true, 2), (true, 8), (false, 64), (true, 8192), (false, 67108864), (false, 6409794732), (false, 10337009876), (true, 17342131784), (true, 6193191614), (false, 15819518428), (true, 25823073509), (true, 11435148018), (false, 20688403893), (true, 15961013928), (false, 8270630972), (true, 2196225184), (true, 14205998994), (false, 25303862459), (true, 4652629663), (false, 20419202321), (true, 18560840900), (true, 27305424030), (false, 15550548930), (false, 744722080), (false, 18630037740), (false, 461128002), (true, 9521979357), (true, 26198280997), (false, 26775429195), (false, 7554934869), (true, 19773057764), (false, 10490028785), (true, 7166696370), (false, 28146753940)]
  exact chain_sound 28146753941 2 0 1 steps (by simp) (by decide)

private theorem power28146753941_5 : (2 : ZMod 28146753941) ^ 5629350788 = (24333019433 : ℕ) := by
  let steps : List (Bool × ℕ) := [(true, 2), (false, 4), (true, 32), (false, 1024), (false, 1048576), (true, 3576448154), (true, 13906687886), (true, 13642755718), (true, 26292272590), (true, 26780468217), (false, 21156182275), (false, 11640848545), (false, 9461550071), (true, 12576881795), (false, 3044987088), (false, 23197029934), (true, 27058426721), (false, 3602695773), (false, 16842401888), (false, 3995288818), (true, 12862563882), (false, 8477484921), (false, 3817691630), (true, 25833551626), (true, 13124046340), (true, 8838058532), (false, 15387331978), (false, 2066876059), (false, 24022670853), (false, 3257175277), (true, 2688798975), (false, 12121985012), (false, 24333019433)]
  exact chain_sound 28146753941 2 0 1 steps (by simp) (by decide)

private theorem power28146753941_7159 : (2 : ZMod 28146753941) ^ 3931660 = (26876990912 : ℕ) := by
  let steps : List (Bool × ℕ) := [(true, 2), (true, 8), (true, 128), (false, 16384), (true, 536870912), (true, 4197861407), (true, 5102690774), (true, 8261527129), (true, 22469951888), (true, 21130075380), (true, 1395638813), (true, 25785299241), (true, 26475238007), (false, 26570863159), (false, 962779033), (false, 13727615592), (false, 7081973203), (false, 22887334092), (true, 437937282), (true, 17747966776), (false, 5371398949), (false, 26876990912)]
  exact chain_sound 28146753941 2 0 1 steps (by simp) (by decide)

private theorem power28146753941_196583 : (2 : ZMod 28146753941) ^ 143180 = (10645794254 : ℕ) := by
  let steps : List (Bool × ℕ) := [(true, 2), (false, 4), (false, 16), (false, 256), (true, 131072), (false, 17179869184), (true, 20303481736), (true, 1890623429), (true, 901316109), (true, 5441014045), (false, 2628288378), (true, 16280485257), (false, 26269853045), (false, 23431502541), (true, 11080904601), (true, 22263404692), (false, 14107978938), (false, 10645794254)]
  exact chain_sound 28146753941 2 0 1 steps (by simp) (by decide)

theorem prime28146753941 : Nat.Prime 28146753941 := by
  apply lucas_primality 28146753941 (2 : ZMod 28146753941) power28146753941_1
  intro q hq hd
  change q ∣ (2 * (2 * (5 * (7159 * 196583)))) at hd
  simp only [hq.dvd_mul, Nat.prime_dvd_prime_iff_eq hq prime2, Nat.prime_dvd_prime_iff_eq hq prime5, Nat.prime_dvd_prime_iff_eq hq prime7159, Nat.prime_dvd_prime_iff_eq hq prime196583] at hd
  rcases hd with h | h | h | h | h
  · subst q
    change (2 : ZMod 28146753941) ^ 14073376970 ≠ 1
    rw [power28146753941_2]
    decide
  · subst q
    change (2 : ZMod 28146753941) ^ 14073376970 ≠ 1
    rw [power28146753941_2]
    decide
  · subst q
    change (2 : ZMod 28146753941) ^ 5629350788 ≠ 1
    rw [power28146753941_5]
    decide
  · subst q
    change (2 : ZMod 28146753941) ^ 3931660 ≠ 1
    rw [power28146753941_7159]
    decide
  · subst q
    change (2 : ZMod 28146753941) ^ 143180 ≠ 1
    rw [power28146753941_196583]
    decide

private theorem power1380775106239_1 : (6 : ZMod 1380775106239) ^ 1380775106238 = (1 : ℕ) := by
  let steps : List (Bool × ℕ) := [(true, 6), (false, 36), (true, 7776), (false, 60466176), (false, 1246733848343), (false, 1144452106821), (false, 1292417296680), (false, 264837912010), (true, 544832131046), (false, 1331960121297), (true, 782442312166), (true, 493369584912), (true, 1357829894886), (true, 273681648721), (true, 904381882325), (false, 135880658239), (false, 1253976321600), (true, 338644174038), (false, 531252490108), (false, 1001298573589), (true, 225390934946), (true, 1142648175535), (true, 155876626570), (false, 1091589593197), (false, 747505029067), (false, 321026281157), (false, 779684144181), (false, 624244816014), (true, 442938647737), (false, 1106250822269), (true, 1022994275691), (true, 1204359179187), (false, 136896499901), (true, 23317913357), (false, 386574248276), (true, 958990770841), (true, 849677589152), (true, 1167852162757), (true, 1095419656419), (true, 1380775106238), (false, 1)]
  exact chain_sound 1380775106239 6 0 1 steps (by simp) (by decide)

private theorem power1380775106239_2 : (6 : ZMod 1380775106239) ^ 690387553119 = (1380775106238 : ℕ) := by
  let steps : List (Bool × ℕ) := [(true, 6), (false, 36), (true, 7776), (false, 60466176), (false, 1246733848343), (false, 1144452106821), (false, 1292417296680), (false, 264837912010), (true, 544832131046), (false, 1331960121297), (true, 782442312166), (true, 493369584912), (true, 1357829894886), (true, 273681648721), (true, 904381882325), (false, 135880658239), (false, 1253976321600), (true, 338644174038), (false, 531252490108), (false, 1001298573589), (true, 225390934946), (true, 1142648175535), (true, 155876626570), (false, 1091589593197), (false, 747505029067), (false, 321026281157), (false, 779684144181), (false, 624244816014), (true, 442938647737), (false, 1106250822269), (true, 1022994275691), (true, 1204359179187), (false, 136896499901), (true, 23317913357), (false, 386574248276), (true, 958990770841), (true, 849677589152), (true, 1167852162757), (true, 1095419656419), (true, 1380775106238)]
  exact chain_sound 1380775106239 6 0 1 steps (by simp) (by decide)

private theorem power1380775106239_3 : (6 : ZMod 1380775106239) ^ 460258368746 = (411625912599 : ℕ) := by
  let steps : List (Bool × ℕ) := [(true, 6), (true, 216), (false, 46656), (true, 13060694016), (false, 1082302866894), (true, 526412841698), (true, 232579073890), (false, 81564073605), (false, 1056242631009), (true, 787417442861), (false, 276116314434), (true, 790051696830), (false, 990880915897), (false, 94067846748), (true, 808432191592), (true, 56524589636), (false, 278593602918), (false, 641634551531), (false, 547067073930), (true, 925301578394), (false, 762090389790), (false, 46738404457), (true, 602837472762), (false, 569242033587), (true, 673729108396), (false, 629448131705), (true, 1087436575364), (true, 94541640872), (true, 702478012214), (false, 1185864841424), (false, 1103084563419), (true, 696981222935), (true, 611035688870), (true, 213163847828), (false, 666200157597), (true, 498459897627), (false, 726874056755), (true, 411625912600), (false, 411625912599)]
  exact chain_sound 1380775106239 6 0 1 steps (by simp) (by decide)

private theorem power1380775106239_11 : (6 : ZMod 1380775106239) ^ 125525009658 = (1162558248951 : ℕ) := by
  let steps : List (Bool × ℕ) := [(true, 6), (true, 216), (true, 279936), (false, 78364164096), (true, 426426294713), (false, 768842151252), (false, 982884679896), (true, 1080550018603), (true, 890179279715), (true, 699566862416), (false, 856630334884), (false, 1049781003649), (true, 957029410649), (true, 359753597648), (true, 1000398978145), (false, 1027010220362), (true, 559116950989), (true, 520400570425), (true, 1007546848391), (true, 1265175238506), (true, 203327195453), (true, 1366334632264), (false, 321086029091), (true, 353939030688), (false, 553396919583), (false, 593522941372), (true, 903751090160), (false, 866406379912), (false, 435091633659), (true, 174579588565), (true, 4928541974), (true, 297997162473), (true, 979668345436), (true, 974663396464), (false, 43707411608), (true, 1069735256914), (false, 1162558248951)]
  exact chain_sound 1380775106239 6 0 1 steps (by simp) (by decide)

private theorem power1380775106239_769 : (6 : ZMod 1380775106239) ^ 1795546302 = (744408540950 : ℕ) := by
  let steps : List (Bool × ℕ) := [(true, 6), (true, 216), (false, 46656), (true, 13060694016), (false, 1082302866894), (true, 526412841698), (true, 232579073890), (false, 81564073605), (false, 1056242631009), (false, 361365424850), (false, 1158315819489), (false, 73615090751), (true, 925514110040), (false, 371945003140), (true, 1151091165546), (true, 613047751944), (true, 686962514920), (false, 1211385245430), (true, 36215835808), (true, 1362022233247), (true, 602565256417), (false, 249746095751), (false, 320848699464), (true, 872483710187), (false, 863635599965), (true, 1035907032715), (true, 802823373917), (true, 800452698382), (true, 1362399999049), (true, 1314977617482), (false, 744408540950)]
  exact chain_sound 1380775106239 6 0 1 steps (by simp) (by decide)

private theorem power1380775106239_27205247 : (6 : ZMod 1380775106239) ^ 50754 = (606774476648 : ℕ) := by
  let steps : List (Bool × ℕ) := [(true, 6), (true, 216), (false, 46656), (false, 2176782336), (false, 260193152898), (true, 1315125689769), (true, 174650577215), (false, 983299097157), (false, 14285859729), (true, 344251978612), (false, 1147938747050), (false, 873125941448), (false, 609309230804), (false, 497581500285), (true, 1317550437440), (false, 606774476648)]
  exact chain_sound 1380775106239 6 0 1 steps (by simp) (by decide)

theorem prime1380775106239 : Nat.Prime 1380775106239 := by
  apply lucas_primality 1380775106239 (6 : ZMod 1380775106239) power1380775106239_1
  intro q hq hd
  change q ∣ (2 * (3 * (11 * (769 * 27205247)))) at hd
  simp only [hq.dvd_mul, Nat.prime_dvd_prime_iff_eq hq prime2, Nat.prime_dvd_prime_iff_eq hq prime3, Nat.prime_dvd_prime_iff_eq hq prime11, Nat.prime_dvd_prime_iff_eq hq prime769, Nat.prime_dvd_prime_iff_eq hq prime27205247] at hd
  rcases hd with h | h | h | h | h
  · subst q
    change (6 : ZMod 1380775106239) ^ 690387553119 ≠ 1
    rw [power1380775106239_2]
    decide
  · subst q
    change (6 : ZMod 1380775106239) ^ 460258368746 ≠ 1
    rw [power1380775106239_3]
    decide
  · subst q
    change (6 : ZMod 1380775106239) ^ 125525009658 ≠ 1
    rw [power1380775106239_11]
    decide
  · subst q
    change (6 : ZMod 1380775106239) ^ 1795546302 ≠ 1
    rw [power1380775106239_769]
    decide
  · subst q
    change (6 : ZMod 1380775106239) ^ 50754 ≠ 1
    rw [power1380775106239_27205247]
    decide

private theorem power40001333182501_1 : (2 : ZMod 40001333182501) ^ 40001333182500 = (1 : ℕ) := by
  let steps : List (Bool × ℕ) := [(true, 2), (false, 4), (false, 16), (true, 512), (false, 262144), (false, 68719476736), (false, 13706857230969), (true, 39170923861949), (true, 35839223029057), (false, 29271725439255), (false, 15638083563937), (false, 25989685662689), (false, 12186301561120), (true, 31399975633035), (true, 24109050955653), (false, 10260637227865), (false, 33176375318728), (false, 15453780837996), (true, 1281362619037), (false, 8413419833874), (false, 23717690674740), (true, 17945509123850), (false, 26587131248092), (true, 17833264571643), (false, 3620500822186), (false, 31269077360266), (false, 14446045713372), (false, 14084992510459), (false, 31008586480990), (true, 34831170972116), (false, 19202532990902), (true, 33618654983495), (false, 37463269519581), (false, 29317756224828), (false, 4714846321417), (false, 9161773084125), (false, 30582400055162), (false, 2376100148913), (false, 1424691382815), (false, 31244504559526), (true, 33255034351839), (false, 36517025869499), (false, 29111331088735), (true, 21780004187531), (false, 40001333182500), (false, 1)]
  exact chain_sound 40001333182501 2 0 1 steps (by simp) (by decide)

private theorem power40001333182501_2 : (2 : ZMod 40001333182501) ^ 20000666591250 = (40001333182500 : ℕ) := by
  let steps : List (Bool × ℕ) := [(true, 2), (false, 4), (false, 16), (true, 512), (false, 262144), (false, 68719476736), (false, 13706857230969), (true, 39170923861949), (true, 35839223029057), (false, 29271725439255), (false, 15638083563937), (false, 25989685662689), (false, 12186301561120), (true, 31399975633035), (true, 24109050955653), (false, 10260637227865), (false, 33176375318728), (false, 15453780837996), (true, 1281362619037), (false, 8413419833874), (false, 23717690674740), (true, 17945509123850), (false, 26587131248092), (true, 17833264571643), (false, 3620500822186), (false, 31269077360266), (false, 14446045713372), (false, 14084992510459), (false, 31008586480990), (true, 34831170972116), (false, 19202532990902), (true, 33618654983495), (false, 37463269519581), (false, 29317756224828), (false, 4714846321417), (false, 9161773084125), (false, 30582400055162), (false, 2376100148913), (false, 1424691382815), (false, 31244504559526), (true, 33255034351839), (false, 36517025869499), (false, 29111331088735), (true, 21780004187531), (false, 40001333182500)]
  exact chain_sound 40001333182501 2 0 1 steps (by simp) (by decide)

private theorem power40001333182501_3 : (2 : ZMod 40001333182501) ^ 13333777727500 = (17906427278700 : ℕ) := by
  let steps : List (Bool × ℕ) := [(true, 2), (true, 8), (false, 64), (false, 4096), (false, 16777216), (false, 1465644433149), (true, 275158541846), (false, 19645033190222), (false, 17305764437170), (false, 16551126770549), (false, 37632093006765), (false, 36597396121003), (true, 22879587863061), (false, 9885409215865), (false, 9244677856601), (false, 3833155233520), (false, 6481411629233), (false, 17478292592721), (true, 13657687926466), (true, 28941491070346), (false, 613195598875), (false, 7123922880358), (false, 5509335453736), (true, 10913448618856), (false, 3384221255591), (true, 12250109011183), (false, 30207090518338), (true, 26138768693148), (true, 19694170683730), (true, 21367017229068), (false, 19026551956579), (false, 5983792377384), (false, 2239258451838), (false, 31970557978345), (false, 13595987669432), (false, 17207797039782), (false, 16119835834228), (false, 37843407557134), (false, 34085056362042), (false, 28379919757112), (true, 35790760979904), (true, 12294721314024), (false, 17906427278701), (false, 17906427278700)]
  exact chain_sound 40001333182501 2 0 1 steps (by simp) (by decide)

private theorem power40001333182501_5 : (2 : ZMod 40001333182501) ^ 8000266636500 = (15137325740887 : ℕ) := by
  let steps : List (Bool × ℕ) := [(true, 2), (true, 8), (true, 128), (false, 16384), (true, 536870912), (false, 20770571792039), (false, 17514131257042), (false, 14199775560768), (true, 38531249857668), (true, 31791399138062), (false, 1375387290325), (true, 4266528423686), (false, 9162791246509), (true, 27126289877721), (true, 18074987594242), (false, 25270301953207), (true, 4873713619619), (false, 11994219512848), (true, 34865368519812), (false, 17900934056370), (false, 30932798229231), (false, 36932847879836), (false, 32857365171095), (true, 28432221436781), (true, 31371656436295), (false, 31954326071182), (true, 33905323202609), (false, 14971101425537), (false, 31768028861905), (false, 29499168495472), (false, 23575553160930), (true, 23327826881458), (true, 20131418399817), (false, 9019387120156), (false, 32653273334948), (true, 17100495498751), (true, 13825539471730), (false, 10113343902915), (true, 33197131313263), (false, 18317853644030), (true, 26388345900799), (false, 1105850768746), (false, 15137325740887)]
  exact chain_sound 40001333182501 2 0 1 steps (by simp) (by decide)

private theorem power40001333182501_5623 : (2 : ZMod 40001333182501) ^ 7113877500 = (25433233649137 : ℕ) := by
  let steps : List (Bool × ℕ) := [(true, 2), (true, 8), (false, 64), (true, 8192), (false, 67108864), (true, 6899288678267), (false, 20877173877649), (false, 15945369194727), (false, 8358194028595), (false, 34981075348682), (false, 28797378768726), (false, 9056979384819), (false, 18490291820721), (false, 33258525014308), (true, 32166515768019), (false, 22286556869013), (true, 16693139218513), (false, 10877393865359), (false, 9547053909969), (true, 22699522967080), (false, 31249077715478), (false, 24574750571660), (true, 2995559028939), (true, 38941280172583), (true, 4599076296836), (true, 39529183332429), (true, 3775980072810), (true, 7248863974083), (true, 23104156239930), (true, 31286833626614), (true, 15360261520362), (false, 34889899452598), (false, 25433233649137)]
  exact chain_sound 40001333182501 2 0 1 steps (by simp) (by decide)

private theorem power40001333182501_948517 : (2 : ZMod 40001333182501) ^ 42172500 = (26094051114811 : ℕ) := by
  let steps : List (Bool × ℕ) := [(true, 2), (false, 4), (true, 32), (false, 1024), (false, 1048576), (false, 1099511627776), (false, 28839464250477), (false, 30055281435245), (true, 38062152237715), (true, 27132761498715), (true, 9854586578364), (false, 13440904496280), (false, 9264027155161), (false, 21671383468158), (false, 36864048196601), (false, 5203835716361), (false, 9750595181533), (false, 11462775082055), (false, 24569426345956), (true, 999426899081), (false, 25147958413653), (true, 16820205903736), (false, 1688458693172), (true, 12973181818533), (false, 27303950829504), (false, 26094051114811)]
  exact chain_sound 40001333182501 2 0 1 steps (by simp) (by decide)

theorem prime40001333182501 : Nat.Prime 40001333182501 := by
  apply lucas_primality 40001333182501 (2 : ZMod 40001333182501) power40001333182501_1
  intro q hq hd
  change q ∣ (2 * (2 * (3 * (5 * (5 * (5 * (5 * (5623 * 948517)))))))) at hd
  simp only [hq.dvd_mul, Nat.prime_dvd_prime_iff_eq hq prime2, Nat.prime_dvd_prime_iff_eq hq prime3, Nat.prime_dvd_prime_iff_eq hq prime5, Nat.prime_dvd_prime_iff_eq hq prime5623, Nat.prime_dvd_prime_iff_eq hq prime948517] at hd
  rcases hd with h | h | h | h | h | h | h | h | h
  · subst q
    change (2 : ZMod 40001333182501) ^ 20000666591250 ≠ 1
    rw [power40001333182501_2]
    decide
  · subst q
    change (2 : ZMod 40001333182501) ^ 20000666591250 ≠ 1
    rw [power40001333182501_2]
    decide
  · subst q
    change (2 : ZMod 40001333182501) ^ 13333777727500 ≠ 1
    rw [power40001333182501_3]
    decide
  · subst q
    change (2 : ZMod 40001333182501) ^ 8000266636500 ≠ 1
    rw [power40001333182501_5]
    decide
  · subst q
    change (2 : ZMod 40001333182501) ^ 8000266636500 ≠ 1
    rw [power40001333182501_5]
    decide
  · subst q
    change (2 : ZMod 40001333182501) ^ 8000266636500 ≠ 1
    rw [power40001333182501_5]
    decide
  · subst q
    change (2 : ZMod 40001333182501) ^ 8000266636500 ≠ 1
    rw [power40001333182501_5]
    decide
  · subst q
    change (2 : ZMod 40001333182501) ^ 7113877500 ≠ 1
    rw [power40001333182501_5623]
    decide
  · subst q
    change (2 : ZMod 40001333182501) ^ 42172500 ≠ 1
    rw [power40001333182501_948517]
    decide

private theorem power80084956161863_1 : (5 : ZMod 80084956161863) ^ 80084956161862 = (1 : ℕ) := by
  let steps : List (Bool × ℕ) := [(true, 5), (false, 25), (false, 625), (true, 1953125), (false, 3814697265625), (false, 25839455046013), (false, 28849623138251), (true, 77637787157249), (true, 47876464323863), (false, 36088936118215), (true, 43391158418307), (false, 38985248571443), (true, 74710143330328), (true, 20332706976657), (false, 27020578225392), (false, 79695883521369), (false, 51531955404196), (true, 34551323662830), (true, 49913235266629), (true, 52055989508943), (false, 66696788803860), (true, 49584507081105), (true, 74107379673100), (false, 7734039070559), (true, 59361880827445), (false, 70266440527939), (true, 67859320985009), (true, 58143470249775), (true, 11225996696413), (false, 62429663434702), (true, 6468690941264), (false, 17138673321133), (false, 37950844205608), (true, 40221033397190), (false, 65344993634990), (false, 175163708379), (true, 66554581450301), (true, 30866115827607), (true, 79678147535882), (false, 67993167025282), (true, 19916879931263), (false, 15383637691284), (false, 56101375709912), (false, 66628918748718), (true, 46230880091604), (true, 80084956161862), (false, 1)]
  exact chain_sound 80084956161863 5 0 1 steps (by simp) (by decide)

private theorem power80084956161863_2 : (5 : ZMod 80084956161863) ^ 40042478080931 = (80084956161862 : ℕ) := by
  let steps : List (Bool × ℕ) := [(true, 5), (false, 25), (false, 625), (true, 1953125), (false, 3814697265625), (false, 25839455046013), (false, 28849623138251), (true, 77637787157249), (true, 47876464323863), (false, 36088936118215), (true, 43391158418307), (false, 38985248571443), (true, 74710143330328), (true, 20332706976657), (false, 27020578225392), (false, 79695883521369), (false, 51531955404196), (true, 34551323662830), (true, 49913235266629), (true, 52055989508943), (false, 66696788803860), (true, 49584507081105), (true, 74107379673100), (false, 7734039070559), (true, 59361880827445), (false, 70266440527939), (true, 67859320985009), (true, 58143470249775), (true, 11225996696413), (false, 62429663434702), (true, 6468690941264), (false, 17138673321133), (false, 37950844205608), (true, 40221033397190), (false, 65344993634990), (false, 175163708379), (true, 66554581450301), (true, 30866115827607), (true, 79678147535882), (false, 67993167025282), (true, 19916879931263), (false, 15383637691284), (false, 56101375709912), (false, 66628918748718), (true, 46230880091604), (true, 80084956161862)]
  exact chain_sound 80084956161863 5 0 1 steps (by simp) (by decide)

private theorem power80084956161863_29 : (5 : ZMod 80084956161863) ^ 2761550212478 = (48424853243737 : ℕ) := by
  let steps : List (Bool × ℕ) := [(true, 5), (false, 25), (true, 3125), (false, 9765625), (false, 15282475478762), (false, 52583215223662), (false, 69262150421104), (false, 56275052258557), (true, 13791011857523), (false, 14263517300763), (true, 53040394197316), (true, 25322238717029), (true, 18820338973901), (true, 63491195051871), (true, 20165910512645), (false, 45497222185910), (false, 41064348322490), (true, 8340023041968), (false, 14374584683185), (false, 18532632051595), (true, 4664556194951), (true, 42043574949859), (true, 35166779845844), (false, 49607831291505), (false, 46372343391117), (false, 5140500041476), (false, 28248123365562), (false, 58128260833652), (true, 9660617431850), (false, 31869344112826), (true, 34608743191823), (true, 76245180579941), (false, 75115041899399), (true, 49825871856172), (false, 36414686664996), (true, 47320635813694), (true, 79437605391618), (true, 3850600967881), (true, 33246493215602), (true, 51339405296959), (true, 16949197552687), (false, 48424853243737)]
  exact chain_sound 80084956161863 5 0 1 steps (by simp) (by decide)

private theorem power80084956161863_1380775106239 : (5 : ZMod 80084956161863) ^ 58 = (32585122918928 : ℕ) := by
  let steps : List (Bool × ℕ) := [(true, 5), (true, 125), (true, 78125), (false, 6103515625), (true, 40823412910657), (false, 32585122918928)]
  exact chain_sound 80084956161863 5 0 1 steps (by simp) (by decide)

theorem prime80084956161863 : Nat.Prime 80084956161863 := by
  apply lucas_primality 80084956161863 (5 : ZMod 80084956161863) power80084956161863_1
  intro q hq hd
  change q ∣ (2 * (29 * 1380775106239)) at hd
  simp only [hq.dvd_mul, Nat.prime_dvd_prime_iff_eq hq prime2, Nat.prime_dvd_prime_iff_eq hq prime29, Nat.prime_dvd_prime_iff_eq hq prime1380775106239] at hd
  rcases hd with h | h | h
  · subst q
    change (5 : ZMod 80084956161863) ^ 40042478080931 ≠ 1
    rw [power80084956161863_2]
    decide
  · subst q
    change (5 : ZMod 80084956161863) ^ 2761550212478 ≠ 1
    rw [power80084956161863_29]
    decide
  · subst q
    change (5 : ZMod 80084956161863) ^ 58 ≠ 1
    rw [power80084956161863_1380775106239]
    decide

private theorem power84946894167461_1 : (2 : ZMod 84946894167461) ^ 84946894167460 = (1 : ℕ) := by
  let steps : List (Bool × ℕ) := [(true, 2), (false, 4), (false, 16), (true, 512), (true, 524288), (false, 274877906944), (true, 18816741030786), (false, 39473508673100), (true, 40390561521504), (false, 4529527810183), (false, 46920149952361), (false, 67459361966272), (false, 19965816431037), (true, 70695560825999), (false, 14830699722017), (false, 62633820684919), (false, 58869363355240), (true, 21448884012940), (true, 48895921215033), (true, 70505522559347), (true, 67670838137975), (false, 51158930394480), (true, 41366287172810), (false, 15913267843028), (true, 2566668487414), (true, 53239994183695), (true, 35976017291286), (false, 15337201117071), (false, 17854452278595), (true, 63381080312295), (true, 54629372415092), (true, 16400203762494), (false, 65900627497869), (false, 68147271452042), (true, 33782032194291), (true, 27260544808878), (true, 19707272136726), (false, 37896606256312), (true, 60020218370103), (true, 37637756145521), (false, 75913900666689), (true, 16144816563774), (false, 16916855848110), (false, 4266933563159), (true, 76413027041142), (false, 84946894167460), (false, 1)]
  exact chain_sound 84946894167461 2 0 1 steps (by simp) (by decide)

private theorem power84946894167461_2 : (2 : ZMod 84946894167461) ^ 42473447083730 = (84946894167460 : ℕ) := by
  let steps : List (Bool × ℕ) := [(true, 2), (false, 4), (false, 16), (true, 512), (true, 524288), (false, 274877906944), (true, 18816741030786), (false, 39473508673100), (true, 40390561521504), (false, 4529527810183), (false, 46920149952361), (false, 67459361966272), (false, 19965816431037), (true, 70695560825999), (false, 14830699722017), (false, 62633820684919), (false, 58869363355240), (true, 21448884012940), (true, 48895921215033), (true, 70505522559347), (true, 67670838137975), (false, 51158930394480), (true, 41366287172810), (false, 15913267843028), (true, 2566668487414), (true, 53239994183695), (true, 35976017291286), (false, 15337201117071), (false, 17854452278595), (true, 63381080312295), (true, 54629372415092), (true, 16400203762494), (false, 65900627497869), (false, 68147271452042), (true, 33782032194291), (true, 27260544808878), (true, 19707272136726), (false, 37896606256312), (true, 60020218370103), (true, 37637756145521), (false, 75913900666689), (true, 16144816563774), (false, 16916855848110), (false, 4266933563159), (true, 76413027041142), (false, 84946894167460)]
  exact chain_sound 84946894167461 2 0 1 steps (by simp) (by decide)

private theorem power84946894167461_5 : (2 : ZMod 84946894167461) ^ 16989378833492 = (84531709377046 : ℕ) := by
  let steps : List (Bool × ℕ) := [(true, 2), (true, 8), (true, 128), (true, 32768), (false, 1073741824), (true, 44513932132568), (true, 15542379171199), (true, 67524652893031), (false, 82620820235504), (false, 72041531172752), (true, 26069627884101), (true, 59057999544337), (true, 43069454683180), (false, 10200408356710), (true, 74641704329180), (false, 71190895338744), (false, 74814456450394), (true, 63961253964572), (false, 11932878527483), (true, 79548820858414), (true, 46959825197418), (true, 32786500520464), (true, 18677001215040), (false, 83912536728407), (false, 52663292262174), (false, 45685710041400), (true, 33347511543860), (true, 65392734338335), (true, 43082283345338), (true, 10612796173797), (true, 2236319972053), (false, 3383079354503), (true, 78627441573550), (true, 75826197101600), (false, 26440695191801), (false, 71255088703104), (false, 74875687261750), (true, 41128778681931), (false, 51459943247563), (true, 34577031302296), (false, 31580012256917), (true, 56586544235685), (false, 33023560046408), (false, 84531709377046)]
  exact chain_sound 84946894167461 2 0 1 steps (by simp) (by decide)

private theorem power84946894167461_13 : (2 : ZMod 84946894167461) ^ 6534376474420 = (57911279148795 : ℕ) := by
  let steps : List (Bool × ℕ) := [(true, 2), (false, 4), (true, 32), (true, 2048), (true, 8388608), (true, 55790594187867), (true, 84457152407297), (false, 14084035747936), (false, 61793798016844), (false, 71415717558346), (true, 36310789432605), (false, 64463576017750), (true, 81197413853839), (true, 59361400767068), (false, 41671714932257), (false, 80849395093920), (true, 58988534394434), (true, 68590087913761), (true, 25004010846097), (false, 31054342935649), (false, 62365577184352), (true, 40447899726346), (true, 75611161020695), (false, 38802159479944), (false, 58466367367528), (false, 27220346722468), (false, 26501634098218), (false, 13759566954464), (true, 27861666483583), (false, 80807896088180), (false, 1631766600304), (false, 68987592352234), (true, 47261094434087), (true, 28891997863371), (true, 28416819872399), (false, 66124920162232), (false, 27532194283605), (true, 57335535863313), (true, 73956997014853), (false, 33363119011360), (true, 21763605451962), (false, 1714436628351), (false, 57911279148795)]
  exact chain_sound 84946894167461 2 0 1 steps (by simp) (by decide)

private theorem power84946894167461_433 : (2 : ZMod 84946894167461) ^ 196182203620 = (76310822369355 : ℕ) := by
  let steps : List (Bool × ℕ) := [(true, 2), (false, 4), (true, 32), (true, 2048), (false, 4194304), (true, 35184372088832), (true, 21206114681855), (false, 10673377535573), (true, 79401100718964), (false, 12914050165502), (true, 69035518662072), (true, 53404930951984), (false, 18084688807371), (true, 56159877023964), (false, 23030486657100), (true, 34725682629357), (false, 65699395506237), (true, 22387873987706), (true, 32729783348028), (true, 23418968534887), (true, 69494207541342), (false, 69497736482827), (true, 5301220595239), (true, 38859079415334), (false, 3233866444847), (true, 11612113768176), (true, 34467140675154), (true, 33436882274733), (false, 39454659242064), (false, 14943130407386), (true, 16956390279355), (true, 58481021384278), (true, 24596620497095), (false, 66020700007190), (false, 8838800012286), (true, 50126131010468), (false, 39987496894085), (false, 76310822369355)]
  exact chain_sound 84946894167461 2 0 1 steps (by simp) (by decide)

private theorem power84946894167461_754546937 : (2 : ZMod 84946894167461) ^ 112580 = (58001320324361 : ℕ) := by
  let steps : List (Bool × ℕ) := [(true, 2), (true, 8), (false, 64), (true, 8192), (true, 134217728), (false, 5656945980252), (true, 46025947381819), (true, 33091072088042), (true, 79618787621868), (true, 68125315700016), (true, 26623397750096), (false, 54218085828691), (false, 73138790439774), (false, 47861954130048), (true, 57964041312651), (false, 36835199419300), (false, 58001320324361)]
  exact chain_sound 84946894167461 2 0 1 steps (by simp) (by decide)

theorem prime84946894167461 : Nat.Prime 84946894167461 := by
  apply lucas_primality 84946894167461 (2 : ZMod 84946894167461) power84946894167461_1
  intro q hq hd
  change q ∣ (2 * (2 * (5 * (13 * (433 * 754546937))))) at hd
  simp only [hq.dvd_mul, Nat.prime_dvd_prime_iff_eq hq prime2, Nat.prime_dvd_prime_iff_eq hq prime5, Nat.prime_dvd_prime_iff_eq hq prime13, Nat.prime_dvd_prime_iff_eq hq prime433, Nat.prime_dvd_prime_iff_eq hq prime754546937] at hd
  rcases hd with h | h | h | h | h | h
  · subst q
    change (2 : ZMod 84946894167461) ^ 42473447083730 ≠ 1
    rw [power84946894167461_2]
    decide
  · subst q
    change (2 : ZMod 84946894167461) ^ 42473447083730 ≠ 1
    rw [power84946894167461_2]
    decide
  · subst q
    change (2 : ZMod 84946894167461) ^ 16989378833492 ≠ 1
    rw [power84946894167461_5]
    decide
  · subst q
    change (2 : ZMod 84946894167461) ^ 6534376474420 ≠ 1
    rw [power84946894167461_13]
    decide
  · subst q
    change (2 : ZMod 84946894167461) ^ 196182203620 ≠ 1
    rw [power84946894167461_433]
    decide
  · subst q
    change (2 : ZMod 84946894167461) ^ 112580 ≠ 1
    rw [power84946894167461_754546937]
    decide

private theorem power84946903393939_1 : (2 : ZMod 84946903393939) ^ 84946903393938 = (1 : ℕ) := by
  let steps : List (Bool × ℕ) := [(true, 2), (false, 4), (false, 16), (true, 512), (true, 524288), (false, 274877906944), (true, 185790179585), (false, 36463865636526), (true, 18944965205507), (false, 35339880142053), (false, 30342581998164), (false, 33322700321873), (false, 30022203494085), (true, 42526493338763), (false, 83891160428644), (false, 49087310490002), (false, 34542921581969), (true, 46752035072787), (true, 41144354881488), (true, 13855897135915), (true, 57877511982528), (true, 83401524221415), (false, 84217198649677), (false, 41044750025849), (false, 32871371298140), (false, 71482881804650), (false, 30482676601303), (false, 32261193000219), (false, 45494221833059), (false, 30451084701934), (false, 75570415108911), (false, 76689310916511), (true, 45131411961455), (true, 6007765521114), (false, 47765392467424), (false, 43294286691203), (true, 81924145753541), (true, 3946606272834), (false, 22344187938058), (true, 70399896771218), (false, 5462861269926), (false, 71047278771812), (true, 75316007643479), (false, 4717834462558), (false, 47854955621179), (true, 84946903393938), (false, 1)]
  exact chain_sound 84946903393939 2 0 1 steps (by simp) (by decide)

private theorem power84946903393939_2 : (2 : ZMod 84946903393939) ^ 42473451696969 = (84946903393938 : ℕ) := by
  let steps : List (Bool × ℕ) := [(true, 2), (false, 4), (false, 16), (true, 512), (true, 524288), (false, 274877906944), (true, 185790179585), (false, 36463865636526), (true, 18944965205507), (false, 35339880142053), (false, 30342581998164), (false, 33322700321873), (false, 30022203494085), (true, 42526493338763), (false, 83891160428644), (false, 49087310490002), (false, 34542921581969), (true, 46752035072787), (true, 41144354881488), (true, 13855897135915), (true, 57877511982528), (true, 83401524221415), (false, 84217198649677), (false, 41044750025849), (false, 32871371298140), (false, 71482881804650), (false, 30482676601303), (false, 32261193000219), (false, 45494221833059), (false, 30451084701934), (false, 75570415108911), (false, 76689310916511), (true, 45131411961455), (true, 6007765521114), (false, 47765392467424), (false, 43294286691203), (true, 81924145753541), (true, 3946606272834), (false, 22344187938058), (true, 70399896771218), (false, 5462861269926), (false, 71047278771812), (true, 75316007643479), (false, 4717834462558), (false, 47854955621179), (true, 84946903393938)]
  exact chain_sound 84946903393939 2 0 1 steps (by simp) (by decide)

private theorem power84946903393939_3 : (2 : ZMod 84946903393939) ^ 28315634464646 = (24863814202747 : ℕ) := by
  let steps : List (Bool × ℕ) := [(true, 2), (true, 8), (false, 64), (false, 4096), (true, 33554432), (true, 43180325442834), (true, 1201756550776), (false, 28920510886608), (false, 39913950515591), (false, 2623861220484), (false, 49320192353959), (false, 45190908568914), (false, 59017449515580), (true, 63561240372208), (false, 48294040701163), (true, 60343565842132), (true, 51476350006139), (true, 32833264455665), (true, 48518613699264), (true, 55585137459161), (true, 48602899424432), (false, 16197390761141), (true, 18219942165436), (false, 54182927805283), (true, 52706430971644), (false, 69017575777849), (true, 25687804635189), (false, 22428866257845), (true, 17656152411701), (false, 55161753609160), (true, 82983457445538), (true, 41910843890840), (true, 60102347987233), (false, 38166198625412), (true, 82292835004647), (true, 1023431984562), (true, 36688161433991), (true, 80127424113375), (false, 18597491169313), (false, 49870720054776), (false, 28995638243938), (false, 30907519134447), (true, 4145568580086), (true, 24863814202748), (false, 24863814202747)]
  exact chain_sound 84946903393939 2 0 1 steps (by simp) (by decide)

private theorem power84946903393939_503 : (2 : ZMod 84946903393939) ^ 168880523646 = (7360461516774 : ℕ) := by
  let steps : List (Bool × ℕ) := [(true, 2), (false, 4), (false, 16), (true, 512), (true, 524288), (true, 549755813888), (false, 371580359170), (true, 36870214910391), (false, 11610562818651), (true, 1312839288516), (false, 6477785545019), (false, 61395356559559), (true, 68022172882744), (false, 20523716344165), (false, 32994885864045), (false, 17172559616711), (false, 14770715406552), (true, 44462478762278), (false, 24089752002284), (false, 26994314893721), (false, 19701707379426), (false, 64548882777572), (false, 31570406373098), (true, 26381564180264), (false, 59068715407701), (false, 31143797642520), (true, 82928110926160), (false, 24027377219927), (false, 75195585241986), (true, 79059106106139), (false, 67423989227762), (true, 47172879592983), (true, 70800449194988), (true, 77788264250416), (true, 14257855157097), (true, 24988525108926), (true, 27952665593525), (false, 7360461516774)]
  exact chain_sound 84946903393939 2 0 1 steps (by simp) (by decide)

private theorem power84946903393939_28146753941 : (2 : ZMod 84946903393939) ^ 3018 = (84303660037769 : ℕ) := by
  let steps : List (Bool × ℕ) := [(true, 2), (false, 4), (true, 32), (true, 2048), (true, 8388608), (true, 55790584961389), (false, 57076047898566), (false, 54092581215875), (true, 77484078483264), (false, 13581155884687), (true, 4772500928679), (false, 84303660037769)]
  exact chain_sound 84946903393939 2 0 1 steps (by simp) (by decide)

theorem prime84946903393939 : Nat.Prime 84946903393939 := by
  apply lucas_primality 84946903393939 (2 : ZMod 84946903393939) power84946903393939_1
  intro q hq hd
  change q ∣ (2 * (3 * (503 * 28146753941))) at hd
  simp only [hq.dvd_mul, Nat.prime_dvd_prime_iff_eq hq prime2, Nat.prime_dvd_prime_iff_eq hq prime3, Nat.prime_dvd_prime_iff_eq hq prime503, Nat.prime_dvd_prime_iff_eq hq prime28146753941] at hd
  rcases hd with h | h | h | h
  · subst q
    change (2 : ZMod 84946903393939) ^ 42473451696969 ≠ 1
    rw [power84946903393939_2]
    decide
  · subst q
    change (2 : ZMod 84946903393939) ^ 28315634464646 ≠ 1
    rw [power84946903393939_3]
    decide
  · subst q
    change (2 : ZMod 84946903393939) ^ 168880523646 ≠ 1
    rw [power84946903393939_503]
    decide
  · subst q
    change (2 : ZMod 84946903393939) ^ 3018 ≠ 1
    rw [power84946903393939_28146753941]
    decide

theorem count_ge : 4 ≤ a 84946903395355 := by
  let hits : Finset (ℕ × ℕ × ℕ) := {(84946903393939, 16, 7), (80084956161863, 30, 25), (84946894167461, 35, 7), (40001333182501, 67, 1)}
  have hc : hits.card = 4 := by decide
  unfold a
  rw [← hc]
  apply Finset.card_le_card
  intro x hx
  simp only [hits, Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · refine Finset.mem_filter.mpr ⟨?_, prime84946903393939, ?_, ?_⟩
    · exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by decide),
        Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨by decide, by decide⟩,
          Finset.mem_Icc.mpr ⟨by decide, by decide⟩⟩⟩
    · exact ⟨42473451696969, by decide⟩
    · change 84946903393939 + Nat.fib 16 + catalan 7 = 84946903395355
      rw [← Nat.fastFib_eq, ← catalanValue_eq]
      decide
  · refine Finset.mem_filter.mpr ⟨?_, prime80084956161863, ?_, ?_⟩
    · exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by decide),
        Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨by decide, by decide⟩,
          Finset.mem_Icc.mpr ⟨by decide, by decide⟩⟩⟩
    · exact ⟨40042478080931, by decide⟩
    · change 80084956161863 + Nat.fib 30 + catalan 25 = 84946903395355
      rw [← Nat.fastFib_eq, ← catalanValue_eq]
      decide
  · refine Finset.mem_filter.mpr ⟨?_, prime84946894167461, ?_, ?_⟩
    · exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by decide),
        Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨by decide, by decide⟩,
          Finset.mem_Icc.mpr ⟨by decide, by decide⟩⟩⟩
    · exact ⟨42473447083730, by decide⟩
    · change 84946894167461 + Nat.fib 35 + catalan 7 = 84946903395355
      rw [← Nat.fastFib_eq, ← catalanValue_eq]
      decide
  · refine Finset.mem_filter.mpr ⟨?_, prime40001333182501, ?_, ?_⟩
    · exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by decide),
        Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨by decide, by decide⟩,
          Finset.mem_Icc.mpr ⟨by decide, by decide⟩⟩⟩
    · exact ⟨20000666591250, by decide⟩
    · change 40001333182501 + Nat.fib 67 + catalan 1 = 84946903395355
      rw [← Nat.fastFib_eq, ← catalanValue_eq]
      decide

theorem count_eq : a 84946903395355 = 4 :=
  le_antisymm HouZengRegression.count_le count_ge

end HouZengFour
