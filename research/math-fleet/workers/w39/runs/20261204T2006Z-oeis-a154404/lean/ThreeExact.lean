import ThreeUpper
import PrattSteps
import WitnessLower

namespace HouZengExactN166783506456973

open HouZengCertificate HouZengPratt OMA.S_oeis_a154404

set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

private theorem prime2 : Nat.Prime 2 := by norm_num
private theorem prime3 : Nat.Prime 3 := by norm_num
private theorem prime5 : Nat.Prime 5 := by norm_num
private theorem prime7 : Nat.Prime 7 := by norm_num
private theorem prime11 : Nat.Prime 11 := by norm_num
private theorem prime17 : Nat.Prime 17 := by norm_num
private theorem prime23 : Nat.Prime 23 := by norm_num
private theorem prime53 : Nat.Prime 53 := by norm_num
private theorem prime59 : Nat.Prime 59 := by norm_num
private theorem prime79 : Nat.Prime 79 := by norm_num
private theorem prime439 : Nat.Prime 439 := by norm_num
private theorem prime1283 : Nat.Prime 1283 := by norm_num
private theorem prime1427 : Nat.Prime 1427 := by norm_num
private theorem prime1907 : Nat.Prime 1907 := by norm_num
private theorem prime46559 : Nat.Prime 46559 := by norm_num
private theorem power145361_1 : (6 : ZMod 145361) ^ 145360 = (1 : ℕ) := by
  let steps : List (Bool × ℕ) := [(true, 6), (false, 36), (false, 1296), (false, 80645), (true, 117144), (true, 50630), (false, 101026), (true, 124698), (true, 60511), (true, 61269), (true, 91299), (true, 138746), (false, 4564), (true, 115477), (false, 100833), (false, 18744), (false, 145360), (false, 1)]
  exact chain_sound 145361 6 0 1 steps (by simp) (by decide)

private theorem power145361_2 : (6 : ZMod 145361) ^ 72680 = (145360 : ℕ) := by
  let steps : List (Bool × ℕ) := [(true, 6), (false, 36), (false, 1296), (false, 80645), (true, 117144), (true, 50630), (false, 101026), (true, 124698), (true, 60511), (true, 61269), (true, 91299), (true, 138746), (false, 4564), (true, 115477), (false, 100833), (false, 18744), (false, 145360)]
  exact chain_sound 145361 6 0 1 steps (by simp) (by decide)

private theorem power145361_5 : (6 : ZMod 145361) ^ 29072 = (50145 : ℕ) := by
  let steps : List (Bool × ℕ) := [(true, 6), (true, 216), (true, 134575), (false, 48996), (false, 116462), (false, 53256), (true, 87668), (true, 36426), (false, 143629), (false, 92604), (true, 7809), (false, 74222), (false, 14106), (false, 125388), (false, 50145)]
  exact chain_sound 145361 6 0 1 steps (by simp) (by decide)

private theorem power145361_23 : (6 : ZMod 145361) ^ 6320 = (142475 : ℕ) := by
  let steps : List (Bool × ℕ) := [(true, 6), (true, 216), (false, 46656), (false, 1361), (false, 107989), (true, 82015), (false, 25311), (true, 99403), (true, 109243), (false, 40310), (false, 50842), (false, 99662), (false, 142475)]
  exact chain_sound 145361 6 0 1 steps (by simp) (by decide)

private theorem power145361_79 : (6 : ZMod 145361) ^ 1840 = (56277 : ℕ) := by
  let steps : List (Bool × ℕ) := [(true, 6), (true, 216), (true, 134575), (false, 48996), (false, 116462), (true, 28814), (true, 103467), (false, 18522), (false, 12524), (false, 6057), (false, 56277)]
  exact chain_sound 145361 6 0 1 steps (by simp) (by decide)

theorem prime145361 : Nat.Prime 145361 := by
  apply lucas_primality 145361 (6 : ZMod 145361) power145361_1
  intro q hq hd
  change q ∣ (2 * (2 * (2 * (2 * (5 * (23 * 79)))))) at hd
  simp only [hq.dvd_mul, Nat.prime_dvd_prime_iff_eq hq prime2, Nat.prime_dvd_prime_iff_eq hq prime5, Nat.prime_dvd_prime_iff_eq hq prime23, Nat.prime_dvd_prime_iff_eq hq prime79] at hd
  rcases hd with h | h | h | h | h | h | h
  · subst q
    change (6 : ZMod 145361) ^ 72680 ≠ 1
    rw [power145361_2]
    decide
  · subst q
    change (6 : ZMod 145361) ^ 72680 ≠ 1
    rw [power145361_2]
    decide
  · subst q
    change (6 : ZMod 145361) ^ 72680 ≠ 1
    rw [power145361_2]
    decide
  · subst q
    change (6 : ZMod 145361) ^ 72680 ≠ 1
    rw [power145361_2]
    decide
  · subst q
    change (6 : ZMod 145361) ^ 29072 ≠ 1
    rw [power145361_5]
    decide
  · subst q
    change (6 : ZMod 145361) ^ 6320 ≠ 1
    rw [power145361_23]
    decide
  · subst q
    change (6 : ZMod 145361) ^ 1840 ≠ 1
    rw [power145361_79]
    decide

private theorem power841931_1 : (2 : ZMod 841931) ^ 841930 = (1 : ℕ) := by
  let steps : List (Bool × ℕ) := [(true, 2), (true, 8), (false, 64), (false, 4096), (true, 719123), (true, 589722), (false, 650700), (true, 44752), (true, 417241), (false, 611487), (false, 481242), (false, 534670), (true, 462734), (true, 674086), (false, 90834), (false, 733687), (true, 61549), (false, 431832), (true, 841930), (false, 1)]
  exact chain_sound 841931 2 0 1 steps (by simp) (by decide)

private theorem power841931_2 : (2 : ZMod 841931) ^ 420965 = (841930 : ℕ) := by
  let steps : List (Bool × ℕ) := [(true, 2), (true, 8), (false, 64), (false, 4096), (true, 719123), (true, 589722), (false, 650700), (true, 44752), (true, 417241), (false, 611487), (false, 481242), (false, 534670), (true, 462734), (true, 674086), (false, 90834), (false, 733687), (true, 61549), (false, 431832), (true, 841930)]
  exact chain_sound 841931 2 0 1 steps (by simp) (by decide)

private theorem power841931_5 : (2 : ZMod 841931) ^ 168386 = (652807 : ℕ) := by
  let steps : List (Bool × ℕ) := [(true, 2), (false, 4), (true, 32), (false, 1024), (false, 206645), (true, 515272), (false, 609272), (false, 782429), (false, 168149), (true, 718718), (true, 329085), (true, 389252), (false, 690951), (false, 520506), (false, 677615), (false, 704548), (true, 200993), (false, 652807)]
  exact chain_sound 841931 2 0 1 steps (by simp) (by decide)

private theorem power841931_59 : (2 : ZMod 841931) ^ 14270 = (45476 : ℕ) := by
  let steps : List (Bool × ℕ) := [(true, 2), (true, 8), (false, 64), (true, 8192), (true, 350699), (true, 174311), (true, 595655), (false, 867), (true, 661447), (true, 327732), (true, 358791), (true, 305493), (true, 53053), (false, 45476)]
  exact chain_sound 841931 2 0 1 steps (by simp) (by decide)

private theorem power841931_1427 : (2 : ZMod 841931) ^ 590 = (434807 : ℕ) := by
  let steps : List (Bool × ℕ) := [(true, 2), (false, 4), (false, 16), (true, 512), (false, 262144), (false, 226585), (true, 461621), (true, 739220), (true, 308182), (false, 434807)]
  exact chain_sound 841931 2 0 1 steps (by simp) (by decide)

theorem prime841931 : Nat.Prime 841931 := by
  apply lucas_primality 841931 (2 : ZMod 841931) power841931_1
  intro q hq hd
  change q ∣ (2 * (5 * (59 * 1427))) at hd
  simp only [hq.dvd_mul, Nat.prime_dvd_prime_iff_eq hq prime2, Nat.prime_dvd_prime_iff_eq hq prime5, Nat.prime_dvd_prime_iff_eq hq prime59, Nat.prime_dvd_prime_iff_eq hq prime1427] at hd
  rcases hd with h | h | h | h
  · subst q
    change (2 : ZMod 841931) ^ 420965 ≠ 1
    rw [power841931_2]
    decide
  · subst q
    change (2 : ZMod 841931) ^ 168386 ≠ 1
    rw [power841931_5]
    decide
  · subst q
    change (2 : ZMod 841931) ^ 14270 ≠ 1
    rw [power841931_59]
    decide
  · subst q
    change (2 : ZMod 841931) ^ 590 ≠ 1
    rw [power841931_1427]
    decide

private theorem power907733_1 : (2 : ZMod 907733) ^ 907732 = (1 : ℕ) := by
  let steps : List (Bool × ℕ) := [(true, 2), (true, 8), (false, 64), (true, 8192), (true, 780977), (true, 418872), (false, 764013), (true, 855703), (true, 522188), (false, 37343), (false, 221761), (true, 288493), (true, 883223), (true, 549441), (false, 648671), (true, 668711), (false, 616930), (true, 326126), (false, 907732), (false, 1)]
  exact chain_sound 907733 2 0 1 steps (by simp) (by decide)

private theorem power907733_2 : (2 : ZMod 907733) ^ 453866 = (907732 : ℕ) := by
  let steps : List (Bool × ℕ) := [(true, 2), (true, 8), (false, 64), (true, 8192), (true, 780977), (true, 418872), (false, 764013), (true, 855703), (true, 522188), (false, 37343), (false, 221761), (true, 288493), (true, 883223), (true, 549441), (false, 648671), (true, 668711), (false, 616930), (true, 326126), (false, 907732)]
  exact chain_sound 907733 2 0 1 steps (by simp) (by decide)

private theorem power907733_7 : (2 : ZMod 907733) ^ 129676 = (132952 : ℕ) := by
  let steps : List (Bool × ℕ) := [(true, 2), (true, 8), (true, 128), (true, 32768), (true, 695103), (true, 118738), (false, 711421), (true, 285925), (false, 856179), (true, 853117), (false, 96818), (false, 474166), (false, 639718), (true, 809472), (true, 244133), (false, 80642), (false, 132952)]
  exact chain_sound 907733 2 0 1 steps (by simp) (by decide)

private theorem power907733_17 : (2 : ZMod 907733) ^ 53396 = (567681 : ℕ) := by
  let steps : List (Bool × ℕ) := [(true, 2), (true, 8), (false, 64), (true, 8192), (false, 844355), (false, 52359), (false, 111221), (false, 433250), (true, 895923), (false, 592951), (false, 480977), (true, 792560), (false, 117600), (true, 895490), (false, 115104), (false, 567681)]
  exact chain_sound 907733 2 0 1 steps (by simp) (by decide)

private theorem power907733_1907 : (2 : ZMod 907733) ^ 476 = (633548 : ℕ) := by
  let steps : List (Bool × ℕ) := [(true, 2), (true, 8), (true, 128), (false, 16384), (true, 400709), (true, 347821), (true, 849466), (false, 121869), (false, 633548)]
  exact chain_sound 907733 2 0 1 steps (by simp) (by decide)

theorem prime907733 : Nat.Prime 907733 := by
  apply lucas_primality 907733 (2 : ZMod 907733) power907733_1
  intro q hq hd
  change q ∣ (2 * (2 * (7 * (17 * 1907)))) at hd
  simp only [hq.dvd_mul, Nat.prime_dvd_prime_iff_eq hq prime2, Nat.prime_dvd_prime_iff_eq hq prime7, Nat.prime_dvd_prime_iff_eq hq prime17, Nat.prime_dvd_prime_iff_eq hq prime1907] at hd
  rcases hd with h | h | h | h | h
  · subst q
    change (2 : ZMod 907733) ^ 453866 ≠ 1
    rw [power907733_2]
    decide
  · subst q
    change (2 : ZMod 907733) ^ 453866 ≠ 1
    rw [power907733_2]
    decide
  · subst q
    change (2 : ZMod 907733) ^ 129676 ≠ 1
    rw [power907733_7]
    decide
  · subst q
    change (2 : ZMod 907733) ^ 53396 ≠ 1
    rw [power907733_17]
    decide
  · subst q
    change (2 : ZMod 907733) ^ 476 ≠ 1
    rw [power907733_1907]
    decide

private theorem power931181_1 : (2 : ZMod 931181) ^ 931180 = (1 : ℕ) := by
  let steps : List (Bool × ℕ) := [(true, 2), (true, 8), (true, 128), (false, 16384), (false, 255328), (false, 405774), (true, 366950), (true, 541533), (false, 226578), (true, 369565), (false, 109593), (true, 506222), (false, 633265), (true, 576806), (true, 486025), (false, 166907), (true, 540525), (true, 781311), (false, 931180), (false, 1)]
  exact chain_sound 931181 2 0 1 steps (by simp) (by decide)

private theorem power931181_2 : (2 : ZMod 931181) ^ 465590 = (931180 : ℕ) := by
  let steps : List (Bool × ℕ) := [(true, 2), (true, 8), (true, 128), (false, 16384), (false, 255328), (false, 405774), (true, 366950), (true, 541533), (false, 226578), (true, 369565), (false, 109593), (true, 506222), (false, 633265), (true, 576806), (true, 486025), (false, 166907), (true, 540525), (true, 781311), (false, 931180)]
  exact chain_sound 931181 2 0 1 steps (by simp) (by decide)

private theorem power931181_5 : (2 : ZMod 931181) ^ 186236 = (295662 : ℕ) := by
  let steps : List (Bool × ℕ) := [(true, 2), (false, 4), (true, 32), (true, 2048), (false, 469580), (true, 637657), (false, 678913), (true, 743844), (true, 672901), (true, 296663), (false, 225716), (true, 13206), (true, 535178), (true, 92322), (true, 503982), (true, 161089), (false, 444994), (false, 295662)]
  exact chain_sound 931181 2 0 1 steps (by simp) (by decide)

private theorem power931181_46559 : (2 : ZMod 931181) ^ 20 = (117395 : ℕ) := by
  let steps : List (Bool × ℕ) := [(true, 2), (false, 4), (true, 32), (false, 1024), (false, 117395)]
  exact chain_sound 931181 2 0 1 steps (by simp) (by decide)

theorem prime931181 : Nat.Prime 931181 := by
  apply lucas_primality 931181 (2 : ZMod 931181) power931181_1
  intro q hq hd
  change q ∣ (2 * (2 * (5 * 46559))) at hd
  simp only [hq.dvd_mul, Nat.prime_dvd_prime_iff_eq hq prime2, Nat.prime_dvd_prime_iff_eq hq prime5, Nat.prime_dvd_prime_iff_eq hq prime46559] at hd
  rcases hd with h | h | h | h
  · subst q
    change (2 : ZMod 931181) ^ 465590 ≠ 1
    rw [power931181_2]
    decide
  · subst q
    change (2 : ZMod 931181) ^ 465590 ≠ 1
    rw [power931181_2]
    decide
  · subst q
    change (2 : ZMod 931181) ^ 186236 ≠ 1
    rw [power931181_5]
    decide
  · subst q
    change (2 : ZMod 931181) ^ 20 ≠ 1
    rw [power931181_46559]
    decide

private theorem power16838621_1 : (2 : ZMod 16838621) ^ 16838620 = (1 : ℕ) := by
  let steps : List (Bool × ℕ) := [(true, 2), (false, 4), (false, 16), (false, 256), (false, 65536), (false, 1118941), (false, 10135647), (false, 7897974), (false, 12193637), (true, 8035547), (true, 16108643), (true, 2599257), (false, 10725461), (true, 14886089), (true, 15931175), (true, 15158927), (true, 4099825), (true, 1938220), (true, 846600), (false, 12495756), (true, 176405), (true, 1904834), (true, 13028952), (false, 16838620), (false, 1)]
  exact chain_sound 16838621 2 0 1 steps (by simp) (by decide)

private theorem power16838621_2 : (2 : ZMod 16838621) ^ 8419310 = (16838620 : ℕ) := by
  let steps : List (Bool × ℕ) := [(true, 2), (false, 4), (false, 16), (false, 256), (false, 65536), (false, 1118941), (false, 10135647), (false, 7897974), (false, 12193637), (true, 8035547), (true, 16108643), (true, 2599257), (false, 10725461), (true, 14886089), (true, 15931175), (true, 15158927), (true, 4099825), (true, 1938220), (true, 846600), (false, 12495756), (true, 176405), (true, 1904834), (true, 13028952), (false, 16838620)]
  exact chain_sound 16838621 2 0 1 steps (by simp) (by decide)

private theorem power16838621_5 : (2 : ZMod 16838621) ^ 3367724 = (15366966 : ℕ) := by
  let steps : List (Bool × ℕ) := [(true, 2), (true, 8), (false, 64), (false, 4096), (true, 16715811), (true, 6621989), (false, 5634825), (true, 7662589), (true, 1307741), (false, 5658458), (false, 14264894), (false, 9748444), (true, 2812388), (true, 10026638), (false, 15217055), (false, 7752859), (true, 2172160), (false, 13268295), (true, 8721986), (true, 12300810), (false, 14791515), (false, 15366966)]
  exact chain_sound 16838621 2 0 1 steps (by simp) (by decide)

private theorem power16838621_841931 : (2 : ZMod 16838621) ^ 20 = (1048576 : ℕ) := by
  let steps : List (Bool × ℕ) := [(true, 2), (false, 4), (true, 32), (false, 1024), (false, 1048576)]
  exact chain_sound 16838621 2 0 1 steps (by simp) (by decide)

theorem prime16838621 : Nat.Prime 16838621 := by
  apply lucas_primality 16838621 (2 : ZMod 16838621) power16838621_1
  intro q hq hd
  change q ∣ (2 * (2 * (5 * 841931))) at hd
  simp only [hq.dvd_mul, Nat.prime_dvd_prime_iff_eq hq prime2, Nat.prime_dvd_prime_iff_eq hq prime5, Nat.prime_dvd_prime_iff_eq hq prime841931] at hd
  rcases hd with h | h | h | h
  · subst q
    change (2 : ZMod 16838621) ^ 8419310 ≠ 1
    rw [power16838621_2]
    decide
  · subst q
    change (2 : ZMod 16838621) ^ 8419310 ≠ 1
    rw [power16838621_2]
    decide
  · subst q
    change (2 : ZMod 16838621) ^ 3367724 ≠ 1
    rw [power16838621_5]
    decide
  · subst q
    change (2 : ZMod 16838621) ^ 20 ≠ 1
    rw [power16838621_841931]
    decide

private theorem power202063453_1 : (5 : ZMod 202063453) ^ 202063452 = (1 : ℕ) := by
  let steps : List (Bool × ℕ) := [(true, 5), (true, 125), (false, 15625), (false, 42077172), (false, 143730011), (false, 79912593), (false, 58516264), (false, 22421406), (true, 16416901), (false, 182134418), (true, 48983580), (true, 166733246), (false, 187179350), (false, 12085546), (true, 135425467), (true, 59716383), (true, 140322977), (true, 157205051), (true, 71571292), (false, 62645617), (false, 178159937), (true, 90494540), (false, 199967496), (true, 73134333), (true, 148901776), (true, 107009093), (false, 202063452), (false, 1)]
  exact chain_sound 202063453 5 0 1 steps (by simp) (by decide)

private theorem power202063453_2 : (5 : ZMod 202063453) ^ 101031726 = (202063452 : ℕ) := by
  let steps : List (Bool × ℕ) := [(true, 5), (true, 125), (false, 15625), (false, 42077172), (false, 143730011), (false, 79912593), (false, 58516264), (false, 22421406), (true, 16416901), (false, 182134418), (true, 48983580), (true, 166733246), (false, 187179350), (false, 12085546), (true, 135425467), (true, 59716383), (true, 140322977), (true, 157205051), (true, 71571292), (false, 62645617), (false, 178159937), (true, 90494540), (false, 199967496), (true, 73134333), (true, 148901776), (true, 107009093), (false, 202063452)]
  exact chain_sound 202063453 5 0 1 steps (by simp) (by decide)

private theorem power202063453_3 : (5 : ZMod 202063453) ^ 67354484 = (60969158 : ℕ) := by
  let steps : List (Bool × ℕ) := [(true, 5), (false, 25), (false, 625), (false, 390625), (false, 29983610), (false, 194813560), (false, 1053636), (false, 12209714), (false, 156051627), (true, 135044485), (true, 131784557), (true, 3090378), (false, 109140292), (true, 17916533), (true, 156049239), (true, 104904671), (true, 169642152), (true, 39663260), (true, 34076669), (false, 108117896), (true, 48458963), (true, 56636988), (true, 122708833), (false, 154316056), (true, 175237897), (false, 60969159), (false, 60969158)]
  exact chain_sound 202063453 5 0 1 steps (by simp) (by decide)

private theorem power202063453_16838621 : (5 : ZMod 202063453) ^ 12 = (42077172 : ℕ) := by
  let steps : List (Bool × ℕ) := [(true, 5), (true, 125), (false, 15625), (false, 42077172)]
  exact chain_sound 202063453 5 0 1 steps (by simp) (by decide)

theorem prime202063453 : Nat.Prime 202063453 := by
  apply lucas_primality 202063453 (5 : ZMod 202063453) power202063453_1
  intro q hq hd
  change q ∣ (2 * (2 * (3 * 16838621))) at hd
  simp only [hq.dvd_mul, Nat.prime_dvd_prime_iff_eq hq prime2, Nat.prime_dvd_prime_iff_eq hq prime3, Nat.prime_dvd_prime_iff_eq hq prime16838621] at hd
  rcases hd with h | h | h | h
  · subst q
    change (5 : ZMod 202063453) ^ 101031726 ≠ 1
    rw [power202063453_2]
    decide
  · subst q
    change (5 : ZMod 202063453) ^ 101031726 ≠ 1
    rw [power202063453_2]
    decide
  · subst q
    change (5 : ZMod 202063453) ^ 67354484 ≠ 1
    rw [power202063453_3]
    decide
  · subst q
    change (5 : ZMod 202063453) ^ 12 ≠ 1
    rw [power202063453_16838621]
    decide

private theorem power3934175429911_1 : (3 : ZMod 3934175429911) ^ 3934175429910 = (1 : ℕ) := by
  let steps : List (Bool × ℕ) := [(true, 3), (true, 27), (true, 2187), (false, 4782969), (false, 3205915305406), (true, 1730183323431), (false, 3367751798862), (false, 1155987574451), (true, 1305755603883), (true, 1334209580038), (true, 3098175139523), (true, 2125526171519), (true, 2895255139486), (true, 3345469796925), (true, 2595551903571), (true, 752875004302), (true, 3442367067910), (true, 3405506253918), (false, 3430123535383), (false, 408380392728), (true, 1508789251170), (false, 108984805028), (false, 3147757333445), (false, 1347777916399), (false, 1285930967412), (true, 2092747130879), (false, 2777925877210), (false, 3060678807245), (false, 2202621302893), (false, 93229848065), (false, 129522030828), (true, 2761279928159), (false, 3812277872548), (true, 301730944732), (false, 3449416531883), (false, 3841078844916), (false, 1772592745709), (true, 1564596895080), (false, 2457112638302), (true, 512923702837), (true, 3934175429910), (false, 1)]
  exact chain_sound 3934175429911 3 0 1 steps (by simp) (by decide)

private theorem power3934175429911_2 : (3 : ZMod 3934175429911) ^ 1967087714955 = (3934175429910 : ℕ) := by
  let steps : List (Bool × ℕ) := [(true, 3), (true, 27), (true, 2187), (false, 4782969), (false, 3205915305406), (true, 1730183323431), (false, 3367751798862), (false, 1155987574451), (true, 1305755603883), (true, 1334209580038), (true, 3098175139523), (true, 2125526171519), (true, 2895255139486), (true, 3345469796925), (true, 2595551903571), (true, 752875004302), (true, 3442367067910), (true, 3405506253918), (false, 3430123535383), (false, 408380392728), (true, 1508789251170), (false, 108984805028), (false, 3147757333445), (false, 1347777916399), (false, 1285930967412), (true, 2092747130879), (false, 2777925877210), (false, 3060678807245), (false, 2202621302893), (false, 93229848065), (false, 129522030828), (true, 2761279928159), (false, 3812277872548), (true, 301730944732), (false, 3449416531883), (false, 3841078844916), (false, 1772592745709), (true, 1564596895080), (false, 2457112638302), (true, 512923702837), (true, 3934175429910)]
  exact chain_sound 3934175429911 3 0 1 steps (by simp) (by decide)

private theorem power3934175429911_3 : (3 : ZMod 3934175429911) ^ 1311391809970 = (769385554255 : ℕ) := by
  let steps : List (Bool × ℕ) := [(true, 3), (false, 9), (false, 81), (true, 19683), (true, 1162261467), (false, 1439532461396), (false, 2075691541587), (false, 2066866847988), (true, 2525690424927), (false, 35607332746), (true, 2886904888633), (false, 673876322777), (true, 382734019058), (false, 1715655588048), (true, 587087746347), (false, 739914992584), (true, 3810054547233), (false, 63313879644), (false, 3007697881079), (false, 2948395076482), (false, 3744254761346), (true, 1119801819655), (false, 1521540813786), (true, 1397888363264), (true, 2604771867888), (false, 753303388001), (false, 1166979904002), (false, 1635288994392), (false, 3188734066997), (false, 3066927989123), (false, 2152856136196), (false, 1526320280920), (true, 1835562428880), (true, 2777344226200), (false, 278732012998), (true, 950405368986), (true, 169692432000), (false, 3314234676742), (false, 256461851419), (true, 769385554256), (false, 769385554255)]
  exact chain_sound 3934175429911 3 0 1 steps (by simp) (by decide)

private theorem power3934175429911_5 : (3 : ZMod 3934175429911) ^ 786835085982 = (1920171140190 : ℕ) := by
  let steps : List (Bool × ℕ) := [(true, 3), (false, 9), (true, 243), (true, 177147), (false, 31381059609), (true, 917149144252), (true, 1616602335071), (true, 2572564541102), (false, 542957719103), (false, 690912802656), (true, 3626203903245), (true, 1118371173673), (false, 1207066938847), (false, 300266419446), (true, 1413656117944), (true, 959560428190), (false, 2474657984828), (false, 3748698970141), (false, 3566518277071), (false, 2656595863404), (false, 1197142693846), (true, 3165548649188), (true, 588638157038), (false, 3879174307450), (true, 1347023198329), (false, 197243217279), (false, 3772821576036), (true, 3596031036061), (true, 1785429508088), (false, 2454692004377), (true, 1645344317338), (false, 428386549914), (true, 467472038840), (false, 630445808900), (false, 3670203554226), (true, 3616808579770), (true, 3489741906708), (true, 1321273432637), (true, 3341700799027), (false, 1920171140190)]
  exact chain_sound 3934175429911 3 0 1 steps (by simp) (by decide)

private theorem power3934175429911_11 : (3 : ZMod 3934175429911) ^ 357652311810 = (1057975135613 : ℕ) := by
  let steps : List (Bool × ℕ) := [(true, 3), (false, 9), (true, 243), (false, 59049), (false, 3486784401), (true, 3459797588493), (true, 3433130763386), (false, 3382528254682), (true, 2377273597604), (false, 631116018948), (false, 620414023032), (false, 1927423607290), (true, 1666035385245), (false, 2350700863538), (true, 2505905343498), (true, 2772890050701), (false, 2647858522321), (true, 1980456314367), (true, 3327959893282), (true, 1173234254603), (true, 2389582014950), (false, 622306873929), (true, 726727045958), (false, 3349743172110), (false, 3386606156196), (true, 2030517758555), (false, 2293965937727), (true, 2203579436775), (true, 3212084948579), (true, 60250161421), (true, 3827538158383), (false, 2706294473012), (false, 3608300253947), (false, 2026807700836), (false, 1605437486123), (false, 3430534767381), (false, 833319223442), (true, 3033545487885), (false, 1057975135613)]
  exact chain_sound 3934175429911 3 0 1 steps (by simp) (by decide)

private theorem power3934175429911_59 : (3 : ZMod 3934175429911) ^ 66680939490 = (2773071812312 : ℕ) := by
  let steps : List (Bool × ℕ) := [(true, 3), (true, 27), (true, 2187), (true, 14348907), (true, 7853787920), (false, 3411952023167), (false, 1610515290921), (false, 3153449699125), (false, 2103352172051), (true, 85567422960), (true, 3740562427967), (false, 2521925050342), (false, 1945685550308), (true, 3479127389870), (true, 707469784083), (true, 3900253856921), (true, 404936892498), (true, 259112598068), (true, 932381901065), (false, 2181903514254), (false, 2078455880167), (true, 1233041813264), (true, 3753226732384), (false, 2528775779718), (false, 3338222193928), (false, 1816843893033), (true, 164308999835), (true, 2289204053005), (true, 3379627166550), (true, 1925280012896), (true, 3649907283329), (false, 253082979757), (false, 1486386998695), (false, 279996312717), (true, 243380011684), (false, 2773071812312)]
  exact chain_sound 3934175429911 3 0 1 steps (by simp) (by decide)

private theorem power3934175429911_202063453 : (3 : ZMod 3934175429911) ^ 19470 = (2738023746110 : ℕ) := by
  let steps : List (Bool × ℕ) := [(true, 3), (false, 9), (false, 81), (true, 19683), (true, 1162261467), (false, 1439532461396), (false, 2075691541587), (false, 2066866847988), (false, 841896808309), (false, 878217576952), (false, 1647072523908), (true, 1515500278713), (true, 889023861918), (true, 683945256703), (false, 2738023746110)]
  exact chain_sound 3934175429911 3 0 1 steps (by simp) (by decide)

theorem prime3934175429911 : Nat.Prime 3934175429911 := by
  apply lucas_primality 3934175429911 (3 : ZMod 3934175429911) power3934175429911_1
  intro q hq hd
  change q ∣ (2 * (3 * (5 * (11 * (59 * 202063453))))) at hd
  simp only [hq.dvd_mul, Nat.prime_dvd_prime_iff_eq hq prime2, Nat.prime_dvd_prime_iff_eq hq prime3, Nat.prime_dvd_prime_iff_eq hq prime5, Nat.prime_dvd_prime_iff_eq hq prime11, Nat.prime_dvd_prime_iff_eq hq prime59, Nat.prime_dvd_prime_iff_eq hq prime202063453] at hd
  rcases hd with h | h | h | h | h | h
  · subst q
    change (3 : ZMod 3934175429911) ^ 1967087714955 ≠ 1
    rw [power3934175429911_2]
    decide
  · subst q
    change (3 : ZMod 3934175429911) ^ 1311391809970 ≠ 1
    rw [power3934175429911_3]
    decide
  · subst q
    change (3 : ZMod 3934175429911) ^ 786835085982 ≠ 1
    rw [power3934175429911_5]
    decide
  · subst q
    change (3 : ZMod 3934175429911) ^ 357652311810 ≠ 1
    rw [power3934175429911_11]
    decide
  · subst q
    change (3 : ZMod 3934175429911) ^ 66680939490 ≠ 1
    rw [power3934175429911_59]
    decide
  · subst q
    change (3 : ZMod 3934175429911) ^ 19470 ≠ 1
    rw [power3934175429911_202063453]
    decide

private theorem power165235368056263_1 : (3 : ZMod 165235368056263) ^ 165235368056262 = (1 : ℕ) := by
  let steps : List (Bool × ℕ) := [(true, 3), (false, 9), (false, 81), (true, 19683), (false, 387420489), (true, 17527937680688), (true, 136038109927055), (false, 151018466486175), (false, 39904612801535), (true, 90199738255186), (false, 109445187457544), (false, 32741173685049), (false, 49793801660200), (true, 156307684192917), (true, 85787843703383), (true, 483871878020), (true, 85210382856871), (true, 19624383892311), (false, 69024090225852), (true, 125231144375375), (true, 35163674646177), (false, 125218675592952), (true, 81063052500538), (true, 35862547459822), (false, 68751490754269), (true, 83288815660879), (true, 38503207961069), (false, 56362794174614), (true, 57785052451526), (false, 43885448239091), (true, 151489164140030), (false, 26343359069656), (true, 91687510418828), (true, 131846519570683), (false, 18825536711613), (true, 16370003863572), (false, 2400913867626), (true, 21111986455707), (false, 88019180195579), (true, 104167333147506), (true, 103216572988922), (true, 38991049926604), (false, 2369180746313), (false, 71342166219118), (false, 112310548957380), (true, 122343081761049), (true, 165235368056262), (false, 1)]
  exact chain_sound 165235368056263 3 0 1 steps (by simp) (by decide)

private theorem power165235368056263_2 : (3 : ZMod 165235368056263) ^ 82617684028131 = (165235368056262 : ℕ) := by
  let steps : List (Bool × ℕ) := [(true, 3), (false, 9), (false, 81), (true, 19683), (false, 387420489), (true, 17527937680688), (true, 136038109927055), (false, 151018466486175), (false, 39904612801535), (true, 90199738255186), (false, 109445187457544), (false, 32741173685049), (false, 49793801660200), (true, 156307684192917), (true, 85787843703383), (true, 483871878020), (true, 85210382856871), (true, 19624383892311), (false, 69024090225852), (true, 125231144375375), (true, 35163674646177), (false, 125218675592952), (true, 81063052500538), (true, 35862547459822), (false, 68751490754269), (true, 83288815660879), (true, 38503207961069), (false, 56362794174614), (true, 57785052451526), (false, 43885448239091), (true, 151489164140030), (false, 26343359069656), (true, 91687510418828), (true, 131846519570683), (false, 18825536711613), (true, 16370003863572), (false, 2400913867626), (true, 21111986455707), (false, 88019180195579), (true, 104167333147506), (true, 103216572988922), (true, 38991049926604), (false, 2369180746313), (false, 71342166219118), (false, 112310548957380), (true, 122343081761049), (true, 165235368056262)]
  exact chain_sound 165235368056263 3 0 1 steps (by simp) (by decide)

private theorem power165235368056263_3 : (3 : ZMod 165235368056263) ^ 55078456018754 = (18279254585310 : ℕ) := by
  let steps : List (Bool × ℕ) := [(true, 3), (true, 27), (false, 729), (false, 531441), (true, 847288609443), (false, 93035108166875), (false, 39411890129730), (false, 111359883578749), (false, 114122454159873), (true, 108049599867487), (false, 58703095976753), (true, 134800814151666), (true, 90563342172805), (true, 150710358552399), (true, 91503707988686), (true, 151568894188722), (true, 150613142464290), (true, 111888096914520), (false, 2727376628960), (false, 95486465744090), (true, 33364299341267), (true, 105554384337163), (true, 86182402462875), (true, 1321405370815), (false, 124335114924134), (false, 115309502350499), (true, 49214032140816), (true, 92593919186986), (true, 24009444874077), (false, 149212466251011), (false, 41521841808852), (true, 3550963139666), (false, 152859513825013), (false, 11449578268313), (false, 82202703558145), (true, 1265051713359), (true, 95745519137226), (true, 134588565768483), (false, 15454446444938), (true, 67659292536494), (false, 53979579603257), (false, 79739149791976), (false, 124007912089607), (false, 61171540880525), (true, 18279254585311), (false, 18279254585310)]
  exact chain_sound 165235368056263 3 0 1 steps (by simp) (by decide)

private theorem power165235368056263_7 : (3 : ZMod 165235368056263) ^ 23605052579466 = (161812149300902 : ℕ) := by
  let steps : List (Bool × ℕ) := [(true, 3), (false, 9), (true, 243), (false, 59049), (true, 10460353203), (false, 128404655000609), (true, 162170395501213), (true, 51587850632717), (true, 153741539507946), (false, 65583070737219), (true, 129286553918582), (true, 27244405340496), (true, 110196799597945), (true, 85553430009414), (true, 58449645842473), (true, 108726291947404), (true, 162264874367692), (true, 109098700612750), (false, 20004245650168), (true, 87461785374197), (false, 88560294901573), (true, 29380384290222), (true, 63062420511040), (false, 72965909980173), (false, 145468450254287), (false, 152039399394492), (true, 98671695960407), (true, 20286634093618), (false, 119625799244881), (false, 78298304332391), (false, 123453764856410), (false, 31217980026039), (true, 4618540954173), (true, 17617136918891), (true, 131826300645237), (true, 86732378886385), (false, 103717636346444), (true, 117121579403082), (false, 41747644628514), (false, 135007706402898), (false, 89972247680313), (true, 145336884858167), (false, 53963351899280), (true, 93181271707664), (false, 161812149300902)]
  exact chain_sound 165235368056263 3 0 1 steps (by simp) (by decide)

private theorem power165235368056263_3934175429911 : (3 : ZMod 165235368056263) ^ 42 = (128404655000609 : ℕ) := by
  let steps : List (Bool × ℕ) := [(true, 3), (false, 9), (true, 243), (false, 59049), (true, 10460353203), (false, 128404655000609)]
  exact chain_sound 165235368056263 3 0 1 steps (by simp) (by decide)

theorem prime165235368056263 : Nat.Prime 165235368056263 := by
  apply lucas_primality 165235368056263 (3 : ZMod 165235368056263) power165235368056263_1
  intro q hq hd
  change q ∣ (2 * (3 * (7 * 3934175429911))) at hd
  simp only [hq.dvd_mul, Nat.prime_dvd_prime_iff_eq hq prime2, Nat.prime_dvd_prime_iff_eq hq prime3, Nat.prime_dvd_prime_iff_eq hq prime7, Nat.prime_dvd_prime_iff_eq hq prime3934175429911] at hd
  rcases hd with h | h | h | h
  · subst q
    change (3 : ZMod 165235368056263) ^ 82617684028131 ≠ 1
    rw [power165235368056263_2]
    decide
  · subst q
    change (3 : ZMod 165235368056263) ^ 55078456018754 ≠ 1
    rw [power165235368056263_3]
    decide
  · subst q
    change (3 : ZMod 165235368056263) ^ 23605052579466 ≠ 1
    rw [power165235368056263_7]
    decide
  · subst q
    change (3 : ZMod 165235368056263) ^ 42 ≠ 1
    rw [power165235368056263_3934175429911]
    decide

private theorem power166783238541247_1 : (3 : ZMod 166783238541247) ^ 166783238541246 = (1 : ℕ) := by
  let steps : List (Bool × ℕ) := [(true, 3), (false, 9), (false, 81), (true, 19683), (false, 387420489), (true, 135945068171710), (true, 82026480983411), (true, 11485107775996), (true, 137841815248435), (false, 39594142258623), (true, 30730783022092), (true, 34432094168265), (false, 39609026412829), (false, 289322736049), (false, 106804235994897), (false, 93467135980505), (false, 112479981150334), (false, 30858837884476), (true, 131788580407022), (true, 69305425836017), (true, 130098581967820), (true, 35365505611824), (true, 5114081638482), (true, 91107631926108), (true, 160867660561325), (false, 119846881338132), (true, 61199775564259), (true, 166527056820859), (false, 86250498166945), (false, 144232673865129), (false, 33773650508228), (false, 52088136546220), (false, 30612559816696), (false, 164990117595785), (false, 10493353683642), (false, 48012983628442), (true, 89363902898980), (true, 125748037811949), (true, 121515367613739), (true, 3097285928298), (true, 140283060451397), (false, 156478068003314), (true, 86503796120829), (true, 61219069629750), (true, 151007854602469), (true, 34676274849393), (true, 166783238541246), (false, 1)]
  exact chain_sound 166783238541247 3 0 1 steps (by simp) (by decide)

private theorem power166783238541247_2 : (3 : ZMod 166783238541247) ^ 83391619270623 = (166783238541246 : ℕ) := by
  let steps : List (Bool × ℕ) := [(true, 3), (false, 9), (false, 81), (true, 19683), (false, 387420489), (true, 135945068171710), (true, 82026480983411), (true, 11485107775996), (true, 137841815248435), (false, 39594142258623), (true, 30730783022092), (true, 34432094168265), (false, 39609026412829), (false, 289322736049), (false, 106804235994897), (false, 93467135980505), (false, 112479981150334), (false, 30858837884476), (true, 131788580407022), (true, 69305425836017), (true, 130098581967820), (true, 35365505611824), (true, 5114081638482), (true, 91107631926108), (true, 160867660561325), (false, 119846881338132), (true, 61199775564259), (true, 166527056820859), (false, 86250498166945), (false, 144232673865129), (false, 33773650508228), (false, 52088136546220), (false, 30612559816696), (false, 164990117595785), (false, 10493353683642), (false, 48012983628442), (true, 89363902898980), (true, 125748037811949), (true, 121515367613739), (true, 3097285928298), (true, 140283060451397), (false, 156478068003314), (true, 86503796120829), (true, 61219069629750), (true, 151007854602469), (true, 34676274849393), (true, 166783238541246)]
  exact chain_sound 166783238541247 3 0 1 steps (by simp) (by decide)

private theorem power166783238541247_3 : (3 : ZMod 166783238541247) ^ 55594412847082 = (114768826267157 : ℕ) := by
  let steps : List (Bool × ℕ) := [(true, 3), (true, 27), (false, 729), (false, 531441), (true, 847288609443), (false, 26591502864679), (true, 140830039010593), (false, 149354310939854), (false, 111600509184593), (true, 140155254608283), (false, 32625353848225), (false, 1754016844388), (false, 164600536718641), (false, 9362218948608), (false, 93611288301173), (false, 119843773300112), (false, 122527036396014), (true, 34067867127524), (false, 139546344114908), (true, 119957858562951), (false, 112092083974854), (true, 63018870471876), (false, 6442751665675), (false, 152411882426775), (true, 67935256229201), (true, 21097808135617), (true, 96062004796574), (false, 78261727203984), (true, 149842363510761), (false, 50937297322168), (true, 53517101829215), (false, 30122090917105), (true, 36492224008750), (false, 129210001123802), (true, 35364542501363), (true, 83891897202328), (true, 84269111599415), (true, 102962049179853), (true, 30921257934290), (true, 36485392810375), (true, 147477587605612), (false, 63369577594326), (true, 105369289414352), (false, 17338137424696), (true, 114768826267158), (false, 114768826267157)]
  exact chain_sound 166783238541247 3 0 1 steps (by simp) (by decide)

private theorem power166783238541247_53 : (3 : ZMod 166783238541247) ^ 3146853557382 = (30167126747165 : ℕ) := by
  let steps : List (Bool × ℕ) := [(true, 3), (false, 9), (true, 243), (true, 177147), (false, 31381059609), (true, 145615794541601), (true, 96249664965885), (true, 9893503886949), (false, 153083093768491), (false, 108839086805745), (true, 31672406367552), (false, 77911255475876), (true, 10060443751845), (false, 119176811001916), (true, 57890955917296), (true, 91492717553686), (true, 99774137452055), (true, 67891505333871), (false, 72399133151477), (false, 18901242076933), (false, 77753180623180), (true, 137349434765777), (false, 119110240518168), (true, 47944148020937), (true, 20928513747789), (false, 73965662891385), (true, 102950817577295), (false, 129220688382825), (true, 70844463372483), (false, 119827372452081), (false, 136730591505456), (true, 77463342879002), (false, 112991408235970), (false, 118066066088338), (true, 147759241247663), (false, 111042657769618), (false, 144793784450890), (false, 110489399778010), (false, 34389171899515), (true, 96456808760000), (true, 163815821272396), (false, 30167126747165)]
  exact chain_sound 166783238541247 3 0 1 steps (by simp) (by decide)

private theorem power166783238541247_439 : (3 : ZMod 166783238541247) ^ 379916260914 = (51829905831606 : ℕ) := by
  let steps : List (Bool × ℕ) := [(true, 3), (false, 9), (true, 243), (true, 177147), (false, 31381059609), (false, 104133011027616), (false, 133285099049336), (false, 156492500681539), (true, 130582698627225), (true, 161538055762719), (true, 102817582804947), (false, 101571493080660), (true, 62254136627282), (false, 33564598008797), (false, 56738890161167), (true, 44930630271629), (true, 4154598040431), (false, 125650292678768), (false, 158159722603109), (false, 35152529518079), (true, 89386064335057), (true, 49866570786251), (false, 111666614387368), (false, 121974205509443), (false, 106144284342428), (false, 22124361196641), (true, 102458134298111), (false, 11461139089441), (true, 10920743066315), (true, 130959055340278), (false, 163871590422158), (false, 23577446619456), (false, 14084682227780), (true, 10041228720290), (true, 53870669392454), (false, 122213645760184), (false, 147364514068303), (true, 125278310514902), (false, 51829905831606)]
  exact chain_sound 166783238541247 3 0 1 steps (by simp) (by decide)

private theorem power166783238541247_1283 : (3 : ZMod 166783238541247) ^ 129994729962 = (107440775225578 : ℕ) := by
  let steps : List (Bool × ℕ) := [(true, 3), (true, 27), (true, 2187), (true, 14348907), (false, 39107893553402), (false, 104245029131013), (true, 94823282786183), (false, 19799573686938), (false, 156423613692342), (false, 114173796922026), (true, 14495789769186), (false, 85143835874592), (false, 134136197375677), (false, 141202948305863), (true, 131790796017631), (false, 117158393123596), (false, 123416142006955), (true, 73924205497250), (false, 17796515230169), (true, 114027193312365), (false, 63593289126205), (false, 29219390793025), (false, 156658901242620), (true, 70426332512046), (false, 115972319350225), (true, 133562162339274), (false, 62678954746062), (false, 37608280041903), (true, 140842247035551), (true, 45642919819470), (true, 86499205953045), (true, 61472107294654), (false, 27801363793833), (true, 11693182904523), (false, 164922986285486), (true, 18009233526968), (false, 107440775225578)]
  exact chain_sound 166783238541247 3 0 1 steps (by simp) (by decide)

private theorem power166783238541247_931181 : (3 : ZMod 166783238541247) ^ 179109366 = (4076906698437 : ℕ) := by
  let steps : List (Bool × ℕ) := [(true, 3), (false, 9), (true, 243), (false, 59049), (true, 10460353203), (false, 11570334558624), (true, 29645113082012), (false, 74798118333509), (true, 142986224706396), (true, 62495918421787), (false, 122136866579349), (false, 17822710170968), (true, 64402347197285), (true, 73217406078556), (true, 37250538555479), (true, 40461473481179), (true, 21869816573985), (true, 77195641402428), (false, 133464293784207), (true, 150391669534567), (true, 75868708597472), (true, 136229755438556), (true, 57666912293299), (true, 15716307213254), (false, 118782260996411), (true, 140997781706912), (true, 55138461728620), (false, 4076906698437)]
  exact chain_sound 166783238541247 3 0 1 steps (by simp) (by decide)

theorem prime166783238541247 : Nat.Prime 166783238541247 := by
  apply lucas_primality 166783238541247 (3 : ZMod 166783238541247) power166783238541247_1
  intro q hq hd
  change q ∣ (2 * (3 * (53 * (439 * (1283 * 931181))))) at hd
  simp only [hq.dvd_mul, Nat.prime_dvd_prime_iff_eq hq prime2, Nat.prime_dvd_prime_iff_eq hq prime3, Nat.prime_dvd_prime_iff_eq hq prime53, Nat.prime_dvd_prime_iff_eq hq prime439, Nat.prime_dvd_prime_iff_eq hq prime1283, Nat.prime_dvd_prime_iff_eq hq prime931181] at hd
  rcases hd with h | h | h | h | h | h
  · subst q
    change (3 : ZMod 166783238541247) ^ 83391619270623 ≠ 1
    rw [power166783238541247_2]
    decide
  · subst q
    change (3 : ZMod 166783238541247) ^ 55594412847082 ≠ 1
    rw [power166783238541247_3]
    decide
  · subst q
    change (3 : ZMod 166783238541247) ^ 3146853557382 ≠ 1
    rw [power166783238541247_53]
    decide
  · subst q
    change (3 : ZMod 166783238541247) ^ 379916260914 ≠ 1
    rw [power166783238541247_439]
    decide
  · subst q
    change (3 : ZMod 166783238541247) ^ 129994729962 ≠ 1
    rw [power166783238541247_1283]
    decide
  · subst q
    change (3 : ZMod 166783238541247) ^ 179109366 ≠ 1
    rw [power166783238541247_931181]
    decide

private theorem power166783506438833_1 : (3 : ZMod 166783506438833) ^ 166783506438832 = (1 : ℕ) := by
  let steps : List (Bool × ℕ) := [(true, 3), (false, 9), (false, 81), (true, 19683), (false, 387420489), (true, 135222012587096), (true, 137585850076525), (true, 156664683082472), (true, 31939615189338), (false, 68476832952740), (true, 33708048840217), (true, 96467121530541), (false, 60580839591828), (false, 115013547150322), (false, 31198755426571), (false, 130543939744557), (false, 86883474926420), (true, 146859149518661), (false, 164191884115073), (false, 20465715279841), (true, 163921304316098), (true, 17201316683300), (true, 115523271970904), (true, 161737100379767), (true, 16860594195320), (false, 68853305642015), (true, 111306500801923), (false, 150410181661010), (false, 23691972649420), (true, 36984135783663), (true, 1478045816244), (true, 53491631525139), (true, 81583971593859), (true, 37245808046746), (false, 96441340943055), (true, 45252967772392), (true, 6785375307596), (false, 148053190521583), (true, 69168430711103), (false, 85065685530163), (true, 6278705146635), (false, 65239691844699), (true, 155628205935465), (true, 98129582938827), (false, 121653743143556), (false, 144490957793050), (false, 166783506438832), (false, 1)]
  exact chain_sound 166783506438833 3 0 1 steps (by simp) (by decide)

private theorem power166783506438833_2 : (3 : ZMod 166783506438833) ^ 83391753219416 = (166783506438832 : ℕ) := by
  let steps : List (Bool × ℕ) := [(true, 3), (false, 9), (false, 81), (true, 19683), (false, 387420489), (true, 135222012587096), (true, 137585850076525), (true, 156664683082472), (true, 31939615189338), (false, 68476832952740), (true, 33708048840217), (true, 96467121530541), (false, 60580839591828), (false, 115013547150322), (false, 31198755426571), (false, 130543939744557), (false, 86883474926420), (true, 146859149518661), (false, 164191884115073), (false, 20465715279841), (true, 163921304316098), (true, 17201316683300), (true, 115523271970904), (true, 161737100379767), (true, 16860594195320), (false, 68853305642015), (true, 111306500801923), (false, 150410181661010), (false, 23691972649420), (true, 36984135783663), (true, 1478045816244), (true, 53491631525139), (true, 81583971593859), (true, 37245808046746), (false, 96441340943055), (true, 45252967772392), (true, 6785375307596), (false, 148053190521583), (true, 69168430711103), (false, 85065685530163), (true, 6278705146635), (false, 65239691844699), (true, 155628205935465), (true, 98129582938827), (false, 121653743143556), (false, 144490957793050), (false, 166783506438832)]
  exact chain_sound 166783506438833 3 0 1 steps (by simp) (by decide)

private theorem power166783506438833_79 : (3 : ZMod 166783506438833) ^ 2111183625808 = (77939428553567 : ℕ) := by
  let steps : List (Bool × ℕ) := [(true, 3), (true, 27), (true, 2187), (true, 14348907), (false, 39107625655816), (true, 17816444485563), (false, 17357791857283), (true, 163841918163437), (true, 155550283556492), (true, 44078811267009), (false, 27300935155822), (false, 78597906928116), (false, 70180754155942), (true, 22605310659583), (true, 43539717153934), (false, 16324254919571), (false, 156918036194272), (false, 155233735758931), (true, 87904082666216), (false, 158160967352871), (true, 67106502815798), (true, 48918123719106), (false, 156381848307083), (false, 100457959841013), (true, 30465220620323), (true, 155326742473524), (false, 60865161336445), (false, 134412563628705), (true, 4799797019892), (true, 123247348735919), (true, 107673404464906), (true, 11215475149642), (false, 153934186735450), (false, 143232867854714), (true, 23287690403267), (false, 97599274791931), (true, 165670780552546), (false, 31883768471220), (false, 49567072308323), (false, 128073281323004), (false, 77939428553567)]
  exact chain_sound 166783506438833 3 0 1 steps (by simp) (by decide)

private theorem power166783506438833_145361 : (3 : ZMod 166783506438833) ^ 1147374512 = (92731974194894 : ℕ) := by
  let steps : List (Bool × ℕ) := [(true, 3), (false, 9), (false, 81), (false, 6561), (true, 129140163), (false, 165614562222102), (false, 104007089678192), (false, 119743208283654), (true, 121515151293785), (true, 43516382206796), (false, 123784524887298), (false, 5903196513809), (false, 54453939973995), (true, 119075805683747), (true, 62137940454378), (true, 112048873359848), (false, 45557976091771), (false, 165273409085108), (false, 15347402021945), (true, 146385427645013), (false, 63856908703464), (true, 146066052603447), (true, 37801362083509), (true, 50185029442357), (false, 163189443609914), (true, 151452177767349), (true, 22430652630114), (false, 59324154789519), (false, 33010983930848), (false, 71107493674888), (false, 92731974194894)]
  exact chain_sound 166783506438833 3 0 1 steps (by simp) (by decide)

private theorem power166783506438833_907733 : (3 : ZMod 166783506438833) ^ 183736304 = (93240980548464 : ℕ) := by
  let steps : List (Bool × ℕ) := [(true, 3), (false, 9), (true, 243), (false, 59049), (true, 10460353203), (true, 7794870642681), (true, 38610201941160), (true, 14985063857971), (false, 26232696456607), (false, 42574543481883), (true, 13412474138579), (true, 104081452304278), (true, 15471282903186), (false, 92449190244827), (false, 77415989746041), (true, 7043015161490), (false, 27679216338057), (true, 153043992484207), (true, 75376291503912), (true, 29842625766752), (true, 107440684015044), (true, 99804230311490), (true, 72644694638623), (true, 92037489601779), (false, 18026461091104), (false, 5056372449630), (false, 121546125154105), (false, 93240980548464)]
  exact chain_sound 166783506438833 3 0 1 steps (by simp) (by decide)

theorem prime166783506438833 : Nat.Prime 166783506438833 := by
  apply lucas_primality 166783506438833 (3 : ZMod 166783506438833) power166783506438833_1
  intro q hq hd
  change q ∣ (2 * (2 * (2 * (2 * (79 * (145361 * 907733)))))) at hd
  simp only [hq.dvd_mul, Nat.prime_dvd_prime_iff_eq hq prime2, Nat.prime_dvd_prime_iff_eq hq prime79, Nat.prime_dvd_prime_iff_eq hq prime145361, Nat.prime_dvd_prime_iff_eq hq prime907733] at hd
  rcases hd with h | h | h | h | h | h | h
  · subst q
    change (3 : ZMod 166783506438833) ^ 83391753219416 ≠ 1
    rw [power166783506438833_2]
    decide
  · subst q
    change (3 : ZMod 166783506438833) ^ 83391753219416 ≠ 1
    rw [power166783506438833_2]
    decide
  · subst q
    change (3 : ZMod 166783506438833) ^ 83391753219416 ≠ 1
    rw [power166783506438833_2]
    decide
  · subst q
    change (3 : ZMod 166783506438833) ^ 83391753219416 ≠ 1
    rw [power166783506438833_2]
    decide
  · subst q
    change (3 : ZMod 166783506438833) ^ 2111183625808 ≠ 1
    rw [power166783506438833_79]
    decide
  · subst q
    change (3 : ZMod 166783506438833) ^ 1147374512 ≠ 1
    rw [power166783506438833_145361]
    decide
  · subst q
    change (3 : ZMod 166783506438833) ^ 183736304 ≠ 1
    rw [power166783506438833_907733]
    decide

theorem count_ge : 3 ≤ a 166783506456973 := by
  let hits : Finset (ℕ × ℕ × ℕ) := {(166783506438833, 22, 7), (166783238541247, 42, 8), (165235368056263, 60, 17)}
  have hc : hits.card = 3 := by decide
  have h : hits.card ≤ a 166783506456973 := by
    apply count_ge_witnesses 166783506456973 hits
    intro x hx
    simp only [hits, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · refine ⟨prime166783506438833, ⟨83391753219416, by decide⟩, by decide, by decide,
        by decide, by decide, ?_⟩
      change 166783506438833 + Nat.fib 22 + catalan 7 = 166783506456973
      rw [← Nat.fastFib_eq, ← catalanValue_eq]
      decide
    · refine ⟨prime166783238541247, ⟨83391619270623, by decide⟩, by decide, by decide,
        by decide, by decide, ?_⟩
      change 166783238541247 + Nat.fib 42 + catalan 8 = 166783506456973
      rw [← Nat.fastFib_eq, ← catalanValue_eq]
      decide
    · refine ⟨prime165235368056263, ⟨82617684028131, by decide⟩, by decide, by decide,
        by decide, by decide, ?_⟩
      change 165235368056263 + Nat.fib 60 + catalan 17 = 166783506456973
      rw [← Nat.fastFib_eq, ← catalanValue_eq]
      decide
  exact hc.symm.le.trans h

theorem count_eq : a 166783506456973 = 3 :=
  le_antisymm HouZengUpperN166783506456973.count_le count_ge

end HouZengExactN166783506456973
