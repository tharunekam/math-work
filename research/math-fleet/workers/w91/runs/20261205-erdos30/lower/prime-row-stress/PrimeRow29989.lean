import CheckpointPowerCertificate
import QuadraticRingCertificate
import Mathlib.Tactic.NormNum.Prime
import CertifiedQuarticInterval

namespace W91.PrimeRow29989

open W91.CheckpointPowerCertificate

private abbrev Q := QuadraticAlgebra (ZMod 29989) (-29133) 14
private def point (a b : ℕ) : Q := ⟨a,b⟩
private def x : Q := QuadraticAlgebra.omega

private def trace899340120 : List (Bool × Q) := [
  (true,point 0 1),
  (true,point 11984 1052),
  (false,point 15038 13119),
  (true,point 1562 26764),
  (false,point 21338 13559),
  (true,point 28911 12825),
  (true,point 13881 7147),
  (false,point 6206 4622),
  (false,point 4822 29375),
  (true,point 25920 25237),
  (true,point 8958 2127),
  (false,point 20109 22340),
  (true,point 5504 27621),
  (false,point 10697 16220),
  (true,point 12258 15259),
  (true,point 23756 24896),
  (false,point 2346 6910),
  (true,point 21019 2296),
  (false,point 28890 14341),
  (true,point 24661 29391),
  (true,point 17576 150),
  (true,point 1267 24037),
  (false,point 25307 12273),
  (true,point 22763 19281),
  (false,point 7759 15280),
  (true,point 21172 2595),
  (true,point 11894 2585),
  (false,point 11819 0),
  (false,point 29988 0),
  (false,point 1 0)]

private theorem power899340120 : x^899340120 = point 1 0 :=
  power_of_trace x trace899340120 899340120 (point 1 0)
    (by decide) (by decide) (by decide)

private def trace449670060 : List (Bool × Q) := [
  (true,point 0 1),
  (true,point 11984 1052),
  (false,point 15038 13119),
  (true,point 1562 26764),
  (false,point 21338 13559),
  (true,point 28911 12825),
  (true,point 13881 7147),
  (false,point 6206 4622),
  (false,point 4822 29375),
  (true,point 25920 25237),
  (true,point 8958 2127),
  (false,point 20109 22340),
  (true,point 5504 27621),
  (false,point 10697 16220),
  (true,point 12258 15259),
  (true,point 23756 24896),
  (false,point 2346 6910),
  (true,point 21019 2296),
  (false,point 28890 14341),
  (true,point 24661 29391),
  (true,point 17576 150),
  (true,point 1267 24037),
  (false,point 25307 12273),
  (true,point 22763 19281),
  (false,point 7759 15280),
  (true,point 21172 2595),
  (true,point 11894 2585),
  (false,point 11819 0),
  (false,point 29988 0)]

private theorem power449670060 : x^449670060 = point 29988 0 :=
  power_of_trace x trace449670060 449670060 (point 29988 0)
    (by decide) (by decide) (by decide)

private def trace299780040 : List (Bool × Q) := [
  (true,point 0 1),
  (false,point 856 14),
  (false,point 842 26712),
  (false,point 23005 6857),
  (true,point 148 13818),
  (true,point 8735 16978),
  (true,point 16433 13125),
  (false,point 5809 7844),
  (true,point 17912 28824),
  (true,point 20630 28079),
  (true,point 3079 14825),
  (true,point 15337 20726),
  (false,point 3145 17495),
  (false,point 28028 26016),
  (true,point 13210 12266),
  (false,point 9295 5788),
  (false,point 5464 13633),
  (false,point 20268 22133),
  (true,point 19003 6969),
  (true,point 25795 3733),
  (true,point 10002 2940),
  (true,point 19837 25888),
  (true,point 2161 9525),
  (false,point 22820 26786),
  (false,point 17515 23060),
  (true,point 12356 2519),
  (false,point 18073 0),
  (false,point 23130 0),
  (false,point 23129 0)]

private theorem power299780040 : x^299780040 = point 23129 0 :=
  power_of_trace x trace299780040 299780040 (point 23129 0)
    (by decide) (by decide) (by decide)

private def trace179868024 : List (Bool × Q) := [
  (true,point 0 1),
  (false,point 856 14),
  (true,point 13854 14942),
  (false,point 23924 8395),
  (true,point 19445 19108),
  (false,point 14765 6935),
  (true,point 3657 7581),
  (true,point 10342 6363),
  (true,point 13419 340),
  (false,point 5505 7258),
  (false,point 27025 303),
  (false,point 15843 28944),
  (true,point 619 18178),
  (false,point 24841 5072),
  (false,point 6366 4212),
  (true,point 25018 15650),
  (false,point 21103 23350),
  (false,point 19890 26412),
  (false,point 23801 9454),
  (true,point 14212 23487),
  (false,point 28340 10511),
  (true,point 18670 9464),
  (true,point 7519 19257),
  (true,point 5047 28201),
  (true,point 13444 4570),
  (false,point 9307 9077),
  (false,point 2810 21351),
  (false,point 4424 10410)]

private theorem power179868024 : x^179868024 = point 4424 10410 :=
  power_of_trace x trace179868024 179868024 (point 4424 10410)
    (by decide) (by decide) (by decide)

private def trace128477160 : List (Bool × Q) := [
  (true,point 0 1),
  (true,point 11984 1052),
  (true,point 13978 18770),
  (true,point 24977 17925),
  (false,point 28464 2616),
  (true,point 794 28724),
  (false,point 15703 1810),
  (true,point 1711 25962),
  (false,point 20369 2033),
  (false,point 244 5201),
  (false,point 6145 23534),
  (false,point 10959 11266),
  (true,point 7868 21995),
  (true,point 28468 16802),
  (false,point 10232 10129),
  (false,point 399 25707),
  (true,point 2202 19666),
  (true,point 10813 16828),
  (true,point 14466 4277),
  (true,point 9677 27255),
  (true,point 5427 10878),
  (true,point 7101 7688),
  (false,point 15157 13355),
  (true,point 5021 7851),
  (false,point 3016 0),
  (false,point 9589 0),
  (false,point 2647 0)]

private theorem power128477160 : x^128477160 = point 2647 0 :=
  power_of_trace x trace128477160 128477160 (point 2647 0)
    (by decide) (by decide) (by decide)

private def trace52902360 : List (Bool × Q) := [
  (true,point 0 1),
  (true,point 11984 1052),
  (false,point 15038 13119),
  (false,point 19031 19831),
  (true,point 8025 21816),
  (false,point 4803 19255),
  (false,point 8995 5630),
  (true,point 29520 11448),
  (true,point 1250 23844),
  (true,point 17889 8509),
  (false,point 4287 1608),
  (false,point 15340 24614),
  (true,point 18649 10752),
  (true,point 27951 24931),
  (true,point 10544 11449),
  (false,point 1779 22599),
  (false,point 10803 6578),
  (true,point 28746 22403),
  (true,point 8040 2286),
  (true,point 3429 12286),
  (false,point 17955 24568),
  (true,point 20555 4399),
  (true,point 10942 2721),
  (false,point 3846 0),
  (false,point 7139 0),
  (false,point 14010 0)]

private theorem power52902360 : x^52902360 = point 14010 0 :=
  power_of_trace x trace52902360 52902360 (point 14010 0)
    (by decide) (by decide) (by decide)

private def trace299880 : List (Bool × Q) := [
  (true,point 0 1),
  (false,point 856 14),
  (false,point 842 26712),
  (true,point 21737 29036),
  (false,point 12542 13666),
  (false,point 18492 6515),
  (true,point 29491 2710),
  (false,point 23600 14958),
  (false,point 5116 20219),
  (true,point 8670 10413),
  (true,point 20550 22780),
  (false,point 1870 13825),
  (true,point 14090 697),
  (true,point 17363 10749),
  (false,point 28966 24023),
  (true,point 21752 14309),
  (false,point 13768 13221),
  (false,point 23639 12370),
  (false,point 8208 15745)]

private theorem power299880 : x^299880 = point 8208 15745 :=
  power_of_trace x trace299880 299880 (point 8208 15745)
    (by decide) (by decide) (by decide)

set_option maxRecDepth 16000 in
theorem order_certificate :
    W91.FiniteRingCertificate.checks
      (QuadraticAlgebra.omega : QuadraticAlgebra (ZMod 29989) (-29133) 14) 899340120 := by
  let S : Finset ℕ := {2,3,5,7,17,2999}
  let e (d : ℕ) : ℕ := if d = 2 then 3 else if d = 3 then 2 else if d = 7 then 2 else 1
  apply checks_of_factor_powers x 899340120 S e (by decide)
  · intro d hd
    change d ∈ ({2,3,5,7,17,2999} : Finset ℕ) at hd
    simp only [Finset.mem_insert,Finset.mem_singleton] at hd
    rcases hd with rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
  · exact power899340120.trans (by decide)
  · intro d hd
    change d ∈ ({2,3,5,7,17,2999} : Finset ℕ) at hd
    simp only [Finset.mem_insert,Finset.mem_singleton] at hd
    rcases hd with rfl|rfl|rfl|rfl|rfl|rfl
    · change x^449670060 ≠ 1
      rw [power449670060]
      decide
    · change x^299780040 ≠ 1
      rw [power299780040]
      decide
    · change x^179868024 ≠ 1
      rw [power179868024]
      decide
    · change x^128477160 ≠ 1
      rw [power128477160]
      decide
    · change x^52902360 ≠ 1
      rw [power52902360]
      decide
    · change x^299880 ≠ 1
      rw [power299880]
      decide

theorem scalar_conditions :
    let t : ZMod 29989 := 14
    let n : ZMod 29989 := 29133
    n*t^2-n^2-n-t = 0 ∧ t^3-5*n*t+n^2+n ≠ 0 := by decide

set_option maxRecDepth 16000 in
theorem interval_bound :
    29989 ≤ Finset.maxSidonSubsetCard (Finset.Icc 1 (899280140 : ℕ)) := by
  let _ : Fact (Nat.Prime 29989) := ⟨by norm_num⟩
  exact W91.CertifiedQuarticInterval.interval_of_prime_row 29989 (by decide)
    14 29133 order_certificate scalar_conditions.1 scalar_conditions.2

end W91.PrimeRow29989
