import CheckpointPowerCertificate
import QuadraticRingCertificate
import Mathlib.Tactic.NormNum.Prime
import CertifiedQuarticInterval

namespace W91.PrimeRow315589

open W91.CheckpointPowerCertificate

private abbrev Q := QuadraticAlgebra (ZMod 315589) (-72235) 3
private def point (a b : ℕ) : Q := ⟨a,b⟩
private def x : Q := QuadraticAlgebra.omega

private def trace99596416920 : List (Bool × Q) := [
  (true,point 0 1),
  (false,point 243354 3),
  (true,point 254561 205558),
  (true,point 260465 19033),
  (true,point 279213 260695),
  (false,point 144881 191885),
  (false,point 78575 133957),
  (true,point 133823 217497),
  (true,point 254765 297202),
  (false,point 208865 104794),
  (false,point 75539 312261),
  (false,point 105637 35600),
  (false,point 288125 101080),
  (false,point 246579 268201),
  (true,point 157491 27420),
  (true,point 127636 291732),
  (false,point 289681 29686),
  (true,point 245327 168460),
  (false,point 182571 159298),
  (false,point 67486 99202),
  (false,point 54956 72892),
  (true,point 264494 50783),
  (false,point 236653 105678),
  (true,point 138579 285454),
  (true,point 265441 130962),
  (false,point 270463 301967),
  (true,point 259458 300829),
  (true,point 253916 144317),
  (true,point 146710 197149),
  (true,point 56225 108292),
  (false,point 39222 43907),
  (false,point 313924 207884),
  (true,point 279187 264854),
  (true,point 307118 216040),
  (false,point 58254 0),
  (false,point 315588 0),
  (false,point 1 0)]

private theorem power99596416920 : x^99596416920 = point 1 0 :=
  power_of_trace x trace99596416920 99596416920 (point 1 0)
    (by decide) (by decide) (by decide)

private def trace49798208460 : List (Bool × Q) := [
  (true,point 0 1),
  (false,point 243354 3),
  (true,point 254561 205558),
  (true,point 260465 19033),
  (true,point 279213 260695),
  (false,point 144881 191885),
  (false,point 78575 133957),
  (true,point 133823 217497),
  (true,point 254765 297202),
  (false,point 208865 104794),
  (false,point 75539 312261),
  (false,point 105637 35600),
  (false,point 288125 101080),
  (false,point 246579 268201),
  (true,point 157491 27420),
  (true,point 127636 291732),
  (false,point 289681 29686),
  (true,point 245327 168460),
  (false,point 182571 159298),
  (false,point 67486 99202),
  (false,point 54956 72892),
  (true,point 264494 50783),
  (false,point 236653 105678),
  (true,point 138579 285454),
  (true,point 265441 130962),
  (false,point 270463 301967),
  (true,point 259458 300829),
  (true,point 253916 144317),
  (true,point 146710 197149),
  (true,point 56225 108292),
  (false,point 39222 43907),
  (false,point 313924 207884),
  (true,point 279187 264854),
  (true,point 307118 216040),
  (false,point 58254 0),
  (false,point 315588 0)]

private theorem power49798208460 : x^49798208460 = point 315588 0 :=
  power_of_trace x trace49798208460 49798208460 (point 315588 0)
    (by decide) (by decide) (by decide)

private def trace33198805640 : List (Bool × Q) := [
  (true,point 0 1),
  (true,point 98884 243363),
  (true,point 151388 69313),
  (true,point 82695 61362),
  (false,point 101244 273762),
  (true,point 128711 257465),
  (true,point 213583 182433),
  (true,point 280399 136951),
  (false,point 122574 158662),
  (true,point 25451 255806),
  (false,point 72258 35453),
  (true,point 90474 126537),
  (true,point 75494 270511),
  (false,point 69365 232027),
  (false,point 61439 262545),
  (true,point 250645 123086),
  (true,point 306554 58667),
  (false,point 198143 276115),
  (true,point 211348 257912),
  (true,point 280777 287528),
  (false,point 255803 298652),
  (false,point 3532 31055),
  (true,point 103256 238152),
  (false,point 268612 118793),
  (false,point 311445 56016),
  (true,point 105065 36844),
  (false,point 244663 80924),
  (true,point 123446 307500),
  (false,point 88780 252798),
  (false,point 244717 127144),
  (false,point 231136 39287),
  (true,point 257439 143963),
  (false,point 146593 0),
  (false,point 105872 0),
  (false,point 105871 0)]

private theorem power33198805640 : x^33198805640 = point 105871 0 :=
  power_of_trace x trace33198805640 33198805640 (point 105871 0)
    (by decide) (by decide) (by decide)

private def trace19919283384 : List (Bool × Q) := [
  (true,point 0 1),
  (false,point 243354 3),
  (false,point 243351 197795),
  (true,point 262638 126144),
  (false,point 80739 283372),
  (true,point 218380 128475),
  (false,point 145294 54863),
  (false,point 125254 133770),
  (false,point 224453 240228),
  (true,point 212572 261651),
  (true,point 275605 164877),
  (false,point 52406 137258),
  (true,point 71893 220147),
  (false,point 21595 207657),
  (false,point 292215 237229),
  (true,point 70429 62226),
  (false,point 177393 201927),
  (false,point 163675 257319),
  (false,point 214859 58385),
  (false,point 246566 154238),
  (false,point 119526 58409),
  (true,point 24724 100387),
  (false,point 256908 206869),
  (false,point 16578 237352),
  (true,point 300131 63612),
  (false,point 77537 135214),
  (false,point 172611 183042),
  (true,point 315518 280661),
  (false,point 178122 235860),
  (true,point 68747 46454),
  (true,point 44296 168635),
  (true,point 242679 166084),
  (false,point 128692 77691),
  (false,point 92245 194516),
  (false,point 143932 265254)]

private theorem power19919283384 : x^19919283384 = point 143932 265254 :=
  power_of_trace x trace19919283384 19919283384 (point 143932 265254)
    (by decide) (by decide) (by decide)

private def trace14228059560 : List (Bool × Q) := [
  (true,point 0 1),
  (true,point 98884 243363),
  (false,point 295909 240057),
  (true,point 297692 178443),
  (false,point 136025 95366),
  (true,point 228854 302626),
  (false,point 53855 242459),
  (false,point 150881 30669),
  (false,point 233499 172787),
  (false,point 155972 115923),
  (false,point 176285 174496),
  (false,point 243286 145469),
  (false,point 32198 16813),
  (false,point 140811 262942),
  (true,point 301533 264078),
  (true,point 209434 268031),
  (true,point 18570 89127),
  (false,point 73062 73578),
  (true,point 32086 104897),
  (true,point 81747 207808),
  (true,point 100813 97965),
  (true,point 241048 265460),
  (false,point 261475 143949),
  (true,point 94821 73862),
  (false,point 98244 259231),
  (true,point 14717 258180),
  (true,point 187184 221129),
  (false,point 197918 24346),
  (true,point 59858 187176),
  (false,point 164743 53850),
  (true,point 189568 84014),
  (false,point 302236 0),
  (false,point 310413 0),
  (false,point 281500 0)]

private theorem power14228059560 : x^14228059560 = point 281500 0 :=
  power_of_trace x trace14228059560 14228059560 (point 281500 0)
    (by decide) (by decide) (by decide)

private def trace9054219720 : List (Bool × Q) := [
  (true,point 0 1),
  (false,point 243354 3),
  (false,point 243351 197795),
  (false,point 310519 43738),
  (false,point 279024 266781),
  (true,point 31589 57745),
  (true,point 176809 295844),
  (false,point 46033 241456),
  (true,point 266770 136697),
  (true,point 188959 178659),
  (true,point 219380 315241),
  (false,point 125951 104319),
  (true,point 39478 308573),
  (false,point 124188 196104),
  (true,point 257755 490),
  (true,point 264192 67206),
  (false,point 180555 310828),
  (false,point 273153 233890),
  (false,point 268000 209362),
  (true,point 132580 35041),
  (true,point 308155 171070),
  (false,point 254295 47014),
  (true,point 2737 308295),
  (true,point 258178 272278),
  (false,point 179587 264884),
  (true,point 284583 138905),
  (true,point 263106 246195),
  (true,point 148550 286031),
  (false,point 194679 272750),
  (false,point 12403 207713),
  (true,point 125952 198025),
  (false,point 59095 251427),
  (false,point 267638 8107),
  (false,point 34566 61004)]

private theorem power9054219720 : x^9054219720 = point 34566 61004 :=
  power_of_trace x trace9054219720 9054219720 (point 34566 61004)
    (by decide) (by decide) (by decide)

private def trace7661262840 : List (Bool × Q) := [
  (true,point 0 1),
  (true,point 98884 243363),
  (true,point 151388 69313),
  (false,point 87011 201843),
  (false,point 154275 233284),
  (true,point 98854 169466),
  (false,point 284824 25033),
  (false,point 120481 99013),
  (false,point 50183 194525),
  (true,point 114270 99344),
  (false,point 195191 51717),
  (true,point 142263 187068),
  (false,point 200500 151283),
  (false,point 287985 167313),
  (true,point 190948 130363),
  (false,point 76524 129088),
  (true,point 274381 198229),
  (true,point 98517 302566),
  (false,point 296759 146496),
  (false,point 79809 9696),
  (true,point 253946 178402),
  (false,point 206926 244067),
  (true,point 145070 264207),
  (true,point 53548 305426),
  (true,point 58703 145402),
  (true,point 90803 266739),
  (true,point 23997 50526),
  (true,point 70718 208056),
  (true,point 248283 143253),
  (true,point 99748 143894),
  (false,point 84758 0),
  (false,point 166157 0),
  (false,point 107340 0)]

private theorem power7661262840 : x^7661262840 = point 107340 0 :=
  power_of_trace x trace7661262840 7661262840 (point 107340 0)
    (by decide) (by decide) (by decide)

private def trace5858612760 : List (Bool × Q) := [
  (true,point 0 1),
  (false,point 243354 3),
  (true,point 254561 205558),
  (false,point 304946 9892),
  (true,point 163114 10101),
  (true,point 111421 224965),
  (true,point 211921 124213),
  (false,point 299068 245610),
  (true,point 49493 257783),
  (false,point 248146 191355),
  (false,point 298442 271557),
  (true,point 310275 301468),
  (true,point 292856 72901),
  (false,point 77003 225524),
  (false,point 207014 262223),
  (true,point 292486 281442),
  (true,point 226655 16867),
  (false,point 147564 23889),
  (true,point 56262 23186),
  (false,point 248195 119199),
  (true,point 213721 214863),
  (false,point 202458 222145),
  (true,point 167900 163646),
  (true,point 297128 158420),
  (false,point 189001 249167),
  (false,point 295103 139999),
  (false,point 93512 302104),
  (false,point 224019 50942),
  (true,point 2614 259395),
  (true,point 110060 31823),
  (false,point 71446 0),
  (false,point 194430 0),
  (false,point 196535 0)]

private theorem power5858612760 : x^5858612760 = point 196535 0 :=
  power_of_trace x trace5858612760 5858612760 (point 196535 0)
    (by decide) (by decide) (by decide)

private def trace5241916680 : List (Bool × Q) := [
  (true,point 0 1),
  (false,point 243354 3),
  (false,point 243351 197795),
  (true,point 262638 126144),
  (true,point 41709 299677),
  (true,point 123570 51979),
  (false,point 15527 216851),
  (false,point 67123 104640),
  (false,point 22672 196018),
  (false,point 277766 278318),
  (true,point 285185 93572),
  (true,point 213257 103128),
  (true,point 57117 176696),
  (false,point 244602 72773),
  (false,point 170718 225929),
  (false,point 35436 310194),
  (true,point 62873 183747),
  (false,point 54715 192104),
  (true,point 51008 130180),
  (false,point 190175 198238),
  (false,point 67902 261800),
  (true,point 211400 104299),
  (true,point 267226 282382),
  (false,point 108523 26089),
  (true,point 220242 92014),
  (false,point 53389 94196),
  (false,point 76824 228512),
  (false,point 124110 61015),
  (false,point 178163 138744),
  (true,point 297630 138487),
  (false,point 135820 107902),
  (false,point 311319 251964),
  (false,point 42927 154808)]

private theorem power5241916680 : x^5241916680 = point 42927 154808 :=
  power_of_trace x trace5241916680 5241916680 (point 42927 154808)
    (by decide) (by decide) (by decide)

private def trace659578920 : List (Bool × Q) := [
  (true,point 0 1),
  (false,point 243354 3),
  (false,point 243351 197795),
  (true,point 262638 126144),
  (true,point 41709 299677),
  (true,point 123570 51979),
  (false,point 15527 216851),
  (true,point 1739 65454),
  (false,point 78111 110077),
  (true,point 108542 129662),
  (false,point 214803 62628),
  (false,point 298845 203249),
  (false,point 303508 151099),
  (false,point 51326 6658),
  (false,point 66390 15165),
  (true,point 135412 128650),
  (true,point 147029 181993),
  (false,point 137139 74471),
  (false,point 66849 143123),
  (false,point 58499 293557),
  (false,point 247258 130442),
  (false,point 181021 298937),
  (false,point 57437 263580),
  (false,point 162772 1779),
  (true,point 204233 22896),
  (false,point 91988 173571),
  (true,point 201194 104413),
  (false,point 208859 16777),
  (false,point 28630 288164),
  (false,point 207579 261478)]

private theorem power659578920 : x^659578920 = point 207579 261478 :=
  power_of_trace x trace659578920 659578920 (point 207579 261478)
    (by decide) (by decide) (by decide)

set_option maxRecDepth 16000 in
theorem order_certificate :
    W91.FiniteRingCertificate.checks
      (QuadraticAlgebra.omega : QuadraticAlgebra (ZMod 315589) (-72235) 3) 99596416920 := by
  let S : Finset ℕ := {2,3,5,7,11,13,17,19,151}
  let e (d : ℕ) : ℕ := if d = 2 then 3 else if d = 17 then 2 else 1
  apply checks_of_factor_powers x 99596416920 S e (by decide)
  · intro d hd
    change d ∈ ({2,3,5,7,11,13,17,19,151} : Finset ℕ) at hd
    simp only [Finset.mem_insert,Finset.mem_singleton] at hd
    rcases hd with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
  · exact power99596416920.trans (by decide)
  · intro d hd
    change d ∈ ({2,3,5,7,11,13,17,19,151} : Finset ℕ) at hd
    simp only [Finset.mem_insert,Finset.mem_singleton] at hd
    rcases hd with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · change x^49798208460 ≠ 1
      rw [power49798208460]
      decide
    · change x^33198805640 ≠ 1
      rw [power33198805640]
      decide
    · change x^19919283384 ≠ 1
      rw [power19919283384]
      decide
    · change x^14228059560 ≠ 1
      rw [power14228059560]
      decide
    · change x^9054219720 ≠ 1
      rw [power9054219720]
      decide
    · change x^7661262840 ≠ 1
      rw [power7661262840]
      decide
    · change x^5858612760 ≠ 1
      rw [power5858612760]
      decide
    · change x^5241916680 ≠ 1
      rw [power5241916680]
      decide
    · change x^659578920 ≠ 1
      rw [power659578920]
      decide

theorem scalar_conditions :
    let t : ZMod 315589 := 3
    let n : ZMod 315589 := 72235
    n*t^2-n^2-n-t = 0 ∧ t^3-5*n*t+n^2+n ≠ 0 := by decide

set_option maxRecDepth 16000 in
theorem interval_bound :
    315589 ≤ Finset.maxSidonSubsetCard (Finset.Icc 1 (99595785740 : ℕ)) := by
  let _ : Fact (Nat.Prime 315589) := ⟨by norm_num⟩
  exact W91.CertifiedQuarticInterval.interval_of_prime_row 315589 (by decide)
    3 72235 order_certificate scalar_conditions.1 scalar_conditions.2

end W91.PrimeRow315589
