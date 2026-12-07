import PrimeRank
import PrimePrefix

namespace A257926Finite.Legendre

open OMA.S_oeis_a257926

private def smallPi (n : ℕ) : ℕ := primePrefix (n+1)

private theorem smallPi_correct (n : ℕ) (h : n < 200000) : smallPi n = n.primeCounting := by
  exact (primePrefix_correct (n := n+1) (by omega)).symm

set_option maxRecDepth 32768
set_option maxHeartbeats 0

private theorem ranked_3 : prime 2 = 3 := by
  apply prime_at_of_count (by decide +kernel)
  exact (primePrefix_correct (n := 3) (by decide)).trans (by decide +kernel)

private theorem ranked_5 : prime 3 = 5 := by
  apply prime_at_of_count (by decide +kernel)
  exact (primePrefix_correct (n := 5) (by decide)).trans (by decide +kernel)

private theorem ranked_7 : prime 4 = 7 := by
  apply prime_at_of_count (by decide +kernel)
  exact (primePrefix_correct (n := 7) (by decide)).trans (by decide +kernel)

private theorem ranked_13 : prime 6 = 13 := by
  apply prime_at_of_count (by decide +kernel)
  exact (primePrefix_correct (n := 13) (by decide)).trans (by decide +kernel)

private theorem ranked_19 : prime 8 = 19 := by
  apply prime_at_of_count (by decide +kernel)
  exact (primePrefix_correct (n := 19) (by decide)).trans (by decide +kernel)

private theorem ranked_23 : prime 9 = 23 := by
  apply prime_at_of_count (by decide +kernel)
  exact (primePrefix_correct (n := 23) (by decide)).trans (by decide +kernel)

private theorem ranked_31 : prime 11 = 31 := by
  apply prime_at_of_count (by decide +kernel)
  exact (primePrefix_correct (n := 31) (by decide)).trans (by decide +kernel)

private theorem ranked_37 : prime 12 = 37 := by
  apply prime_at_of_count (by decide +kernel)
  exact (primePrefix_correct (n := 37) (by decide)).trans (by decide +kernel)

private theorem ranked_47 : prime 15 = 47 := by
  apply prime_at_of_count (by decide +kernel)
  exact (primePrefix_correct (n := 47) (by decide)).trans (by decide +kernel)

private theorem ranked_71 : prime 20 = 71 := by
  apply prime_at_of_count (by decide +kernel)
  exact (primePrefix_correct (n := 71) (by decide)).trans (by decide +kernel)

private theorem ranked_73 : prime 21 = 73 := by
  apply prime_at_of_count (by decide +kernel)
  exact (primePrefix_correct (n := 73) (by decide)).trans (by decide +kernel)

private theorem ranked_79 : prime 22 = 79 := by
  apply prime_at_of_count (by decide +kernel)
  exact (primePrefix_correct (n := 79) (by decide)).trans (by decide +kernel)

private theorem ranked_89 : prime 24 = 89 := by
  apply prime_at_of_count (by decide +kernel)
  exact (primePrefix_correct (n := 89) (by decide)).trans (by decide +kernel)

private theorem ranked_107 : prime 28 = 107 := by
  apply prime_at_of_count (by decide +kernel)
  exact (primePrefix_correct (n := 107) (by decide)).trans (by decide +kernel)

private theorem ranked_113 : prime 30 = 113 := by
  apply prime_at_of_count (by decide +kernel)
  exact (primePrefix_correct (n := 113) (by decide)).trans (by decide +kernel)

private theorem ranked_131 : prime 32 = 131 := by
  apply prime_at_of_count (by decide +kernel)
  exact (primePrefix_correct (n := 131) (by decide)).trans (by decide +kernel)

private theorem ranked_149 : prime 35 = 149 := by
  apply prime_at_of_count (by decide +kernel)
  exact (primePrefix_correct (n := 149) (by decide)).trans (by decide +kernel)

private theorem ranked_151 : prime 36 = 151 := by
  apply prime_at_of_count (by decide +kernel)
  exact (primePrefix_correct (n := 151) (by decide)).trans (by decide +kernel)

private theorem ranked_157 : prime 37 = 157 := by
  apply prime_at_of_count (by decide +kernel)
  exact (primePrefix_correct (n := 157) (by decide)).trans (by decide +kernel)

private theorem ranked_173 : prime 40 = 173 := by
  apply prime_at_of_count (by decide +kernel)
  exact (primePrefix_correct (n := 173) (by decide)).trans (by decide +kernel)

private theorem ranked_179 : prime 41 = 179 := by
  apply prime_at_of_count (by decide +kernel)
  exact (primePrefix_correct (n := 179) (by decide)).trans (by decide +kernel)

private theorem ranked_191 : prime 43 = 191 := by
  apply prime_at_of_count (by decide +kernel)
  exact (primePrefix_correct (n := 191) (by decide)).trans (by decide +kernel)

private theorem ranked_211 : prime 47 = 211 := by
  apply prime_at_of_count (by decide +kernel)
  exact (primePrefix_correct (n := 211) (by decide)).trans (by decide +kernel)

private theorem ranked_223 : prime 48 = 223 := by
  apply prime_at_of_count (by decide +kernel)
  exact (primePrefix_correct (n := 223) (by decide)).trans (by decide +kernel)

private theorem ranked_227 : prime 49 = 227 := by
  apply prime_at_of_count (by decide +kernel)
  exact (primePrefix_correct (n := 227) (by decide)).trans (by decide +kernel)

private theorem ranked_229 : prime 50 = 229 := by
  apply prime_at_of_count (by decide +kernel)
  exact (primePrefix_correct (n := 229) (by decide)).trans (by decide +kernel)

private theorem ranked_233 : prime 51 = 233 := by
  apply prime_at_of_count (by decide +kernel)
  exact (primePrefix_correct (n := 233) (by decide)).trans (by decide +kernel)

private theorem ranked_239 : prime 52 = 239 := by
  apply prime_at_of_count (by decide +kernel)
  exact (primePrefix_correct (n := 239) (by decide)).trans (by decide +kernel)

private theorem ranked_271 : prime 58 = 271 := by
  apply prime_at_of_count (by decide +kernel)
  exact (primePrefix_correct (n := 271) (by decide)).trans (by decide +kernel)

private theorem ranked_281 : prime 60 = 281 := by
  apply prime_at_of_count (by decide +kernel)
  exact (primePrefix_correct (n := 281) (by decide)).trans (by decide +kernel)

private theorem ranked_311 : prime 64 = 311 := by
  apply prime_at_of_count (by decide +kernel)
  exact (primePrefix_correct (n := 311) (by decide)).trans (by decide +kernel)

private theorem ranked_331 : prime 67 = 331 := by
  apply prime_at_of_count (by decide +kernel)
  exact (primePrefix_correct (n := 331) (by decide)).trans (by decide +kernel)

private theorem ranked_337 : prime 68 = 337 := by
  apply prime_at_of_count (by decide +kernel)
  exact (primePrefix_correct (n := 337) (by decide)).trans (by decide +kernel)

private theorem ranked_353 : prime 71 = 353 := by
  apply prime_at_of_count (by decide +kernel)
  exact (primePrefix_correct (n := 353) (by decide)).trans (by decide +kernel)

private theorem ranked_389 : prime 77 = 389 := by
  apply prime_at_of_count (by decide +kernel)
  exact (primePrefix_correct (n := 389) (by decide)).trans (by decide +kernel)

private theorem ranked_401 : prime 79 = 401 := by
  apply prime_at_of_count (by decide +kernel)
  exact (primePrefix_correct (n := 401) (by decide)).trans (by decide +kernel)

private theorem ranked_409 : prime 80 = 409 := by
  apply prime_at_of_count (by decide +kernel)
  exact (primePrefix_correct (n := 409) (by decide)).trans (by decide +kernel)

private theorem ranked_419 : prime 81 = 419 := by
  apply prime_at_of_count (by decide +kernel)
  exact (primePrefix_correct (n := 419) (by decide)).trans (by decide +kernel)

private theorem ranked_421 : prime 82 = 421 := by
  apply prime_at_of_count (by decide +kernel)
  exact (primePrefix_correct (n := 421) (by decide)).trans (by decide +kernel)

private theorem ranked_433 : prime 84 = 433 := by
  apply prime_at_of_count (by decide +kernel)
  exact (primePrefix_correct (n := 433) (by decide)).trans (by decide +kernel)

private theorem ranked_487 : prime 93 = 487 := by
  apply prime_at_of_count (by decide +kernel)
  exact (primePrefix_correct (n := 487) (by decide)).trans (by decide +kernel)

private theorem ranked_569 : prime 104 = 569 := by
  apply prime_at_of_count (by decide +kernel)
  exact (primePrefix_correct (n := 569) (by decide)).trans (by decide +kernel)

private theorem ranked_593 : prime 108 = 593 := by
  apply prime_at_of_count (by decide +kernel)
  exact (primePrefix_correct (n := 593) (by decide)).trans (by decide +kernel)

private theorem ranked_613 : prime 112 = 613 := by
  apply prime_at_of_count (by decide +kernel)
  exact (primePrefix_correct (n := 613) (by decide)).trans (by decide +kernel)

private theorem ranked_619 : prime 114 = 619 := by
  apply prime_at_of_count (by decide +kernel)
  exact (primePrefix_correct (n := 619) (by decide)).trans (by decide +kernel)

private theorem ranked_631 : prime 115 = 631 := by
  apply prime_at_of_count (by decide +kernel)
  exact (primePrefix_correct (n := 631) (by decide)).trans (by decide +kernel)

private theorem ranked_643 : prime 117 = 643 := by
  apply prime_at_of_count (by decide +kernel)
  exact (primePrefix_correct (n := 643) (by decide)).trans (by decide +kernel)

private theorem ranked_659 : prime 120 = 659 := by
  apply prime_at_of_count (by decide +kernel)
  exact (primePrefix_correct (n := 659) (by decide)).trans (by decide +kernel)

private theorem ranked_701 : prime 126 = 701 := by
  apply prime_at_of_count (by decide +kernel)
  exact (primePrefix_correct (n := 701) (by decide)).trans (by decide +kernel)

private theorem ranked_743 : prime 132 = 743 := by
  apply prime_at_of_count (by decide +kernel)
  exact (primePrefix_correct (n := 743) (by decide)).trans (by decide +kernel)

private theorem ranked_827 : prime 144 = 827 := by
  apply prime_at_of_count (by decide +kernel)
  exact (primePrefix_correct (n := 827) (by decide)).trans (by decide +kernel)

private theorem ranked_881 : prime 152 = 881 := by
  apply prime_at_of_count (by decide +kernel)
  exact (primePrefix_correct (n := 881) (by decide)).trans (by decide +kernel)

private theorem ranked_911 : prime 156 = 911 := by
  apply prime_at_of_count (by decide +kernel)
  exact (primePrefix_correct (n := 911) (by decide)).trans (by decide +kernel)

private theorem ranked_977 : prime 165 = 977 := by
  apply prime_at_of_count (by decide +kernel)
  exact (primePrefix_correct (n := 977) (by decide)).trans (by decide +kernel)

private theorem ranked_1019 : prime 171 = 1019 := by
  apply prime_at_of_count (by decide +kernel)
  exact (primePrefix_correct (n := 1019) (by decide)).trans (by decide +kernel)

private theorem ranked_1091 : prime 182 = 1091 := by
  apply prime_at_of_count (by decide +kernel)
  exact (primePrefix_correct (n := 1091) (by decide)).trans (by decide +kernel)

private theorem ranked_1151 : prime 190 = 1151 := by
  apply prime_at_of_count (by decide +kernel)
  exact (primePrefix_correct (n := 1151) (by decide)).trans (by decide +kernel)

private theorem ranked_1283 : prime 208 = 1283 := by
  apply prime_at_of_count (by decide +kernel)
  exact (primePrefix_correct (n := 1283) (by decide)).trans (by decide +kernel)

private theorem ranked_1289 : prime 209 = 1289 := by
  apply prime_at_of_count (by decide +kernel)
  exact (primePrefix_correct (n := 1289) (by decide)).trans (by decide +kernel)

private theorem ranked_1367 : prime 219 = 1367 := by
  apply prime_at_of_count (by decide +kernel)
  exact (primePrefix_correct (n := 1367) (by decide)).trans (by decide +kernel)

private theorem ranked_1453 : prime 231 = 1453 := by
  apply prime_at_of_count (by decide +kernel)
  exact (primePrefix_correct (n := 1453) (by decide)).trans (by decide +kernel)

private theorem ranked_1493 : prime 238 = 1493 := by
  apply prime_at_of_count (by decide +kernel)
  exact (primePrefix_correct (n := 1493) (by decide)).trans (by decide +kernel)

private theorem ranked_1579 : prime 249 = 1579 := by
  apply prime_at_of_count (by decide +kernel)
  exact (primePrefix_correct (n := 1579) (by decide)).trans (by decide +kernel)

private theorem ranked_1613 : prime 255 = 1613 := by
  apply prime_at_of_count (by decide +kernel)
  exact (primePrefix_correct (n := 1613) (by decide)).trans (by decide +kernel)

private theorem ranked_1627 : prime 258 = 1627 := by
  apply prime_at_of_count (by decide +kernel)
  exact (primePrefix_correct (n := 1627) (by decide)).trans (by decide +kernel)

private theorem ranked_1657 : prime 260 = 1657 := by
  apply prime_at_of_count (by decide +kernel)
  exact (primePrefix_correct (n := 1657) (by decide)).trans (by decide +kernel)

private theorem ranked_1753 : prime 273 = 1753 := by
  apply prime_at_of_count (by decide +kernel)
  exact (primePrefix_correct (n := 1753) (by decide)).trans (by decide +kernel)

private theorem ranked_1783 : prime 276 = 1783 := by
  apply prime_at_of_count (by decide +kernel)
  exact (primePrefix_correct (n := 1783) (by decide)).trans (by decide +kernel)

private theorem ranked_1811 : prime 280 = 1811 := by
  apply prime_at_of_count (by decide +kernel)
  exact (primePrefix_correct (n := 1811) (by decide)).trans (by decide +kernel)

private theorem ranked_2011 : prime 305 = 2011 := by
  apply prime_at_of_count (by decide +kernel)
  exact (primePrefix_correct (n := 2011) (by decide)).trans (by decide +kernel)

private theorem ranked_2087 : prime 315 = 2087 := by
  apply prime_at_of_count (by decide +kernel)
  exact (primePrefix_correct (n := 2087) (by decide)).trans (by decide +kernel)

private theorem ranked_2137 : prime 322 = 2137 := by
  apply prime_at_of_count (by decide +kernel)
  exact (primePrefix_correct (n := 2137) (by decide)).trans (by decide +kernel)

private theorem ranked_2347 : prime 348 = 2347 := by
  apply prime_at_of_count (by decide +kernel)
  exact (primePrefix_correct (n := 2347) (by decide)).trans (by decide +kernel)

private theorem ranked_2383 : prime 354 = 2383 := by
  apply prime_at_of_count (by decide +kernel)
  exact (primePrefix_correct (n := 2383) (by decide)).trans (by decide +kernel)

private theorem ranked_2447 : prime 363 = 2447 := by
  apply prime_at_of_count (by decide +kernel)
  exact (primePrefix_correct (n := 2447) (by decide)).trans (by decide +kernel)

private theorem ranked_2767 : prime 403 = 2767 := by
  apply prime_at_of_count (by decide +kernel)
  exact (primePrefix_correct (n := 2767) (by decide)).trans (by decide +kernel)

private theorem ranked_2887 : prime 418 = 2887 := by
  apply prime_at_of_count (by decide +kernel)
  exact (primePrefix_correct (n := 2887) (by decide)).trans (by decide +kernel)

private theorem ranked_3181 : prime 450 = 3181 := by
  apply prime_at_of_count (by decide +kernel)
  exact (primePrefix_correct (n := 3181) (by decide)).trans (by decide +kernel)

private theorem ranked_3571 : prime 500 = 3571 := by
  apply prime_at_of_count (by decide +kernel)
  exact (primePrefix_correct (n := 3571) (by decide)).trans (by decide +kernel)

private theorem ranked_3697 : prime 516 = 3697 := by
  apply prime_at_of_count (by decide +kernel)
  exact (primePrefix_correct (n := 3697) (by decide)).trans (by decide +kernel)

private theorem ranked_4003 : prime 552 = 4003 := by
  apply prime_at_of_count (by decide +kernel)
  exact (primePrefix_correct (n := 4003) (by decide)).trans (by decide +kernel)

private theorem ranked_4073 : prime 561 = 4073 := by
  apply prime_at_of_count (by decide +kernel)
  exact (primePrefix_correct (n := 4073) (by decide)).trans (by decide +kernel)

private theorem ranked_4201 : prime 575 = 4201 := by
  apply prime_at_of_count (by decide +kernel)
  exact (primePrefix_correct (n := 4201) (by decide)).trans (by decide +kernel)

private theorem ranked_4337 : prime 592 = 4337 := by
  apply prime_at_of_count (by decide +kernel)
  exact (primePrefix_correct (n := 4337) (by decide)).trans (by decide +kernel)

private theorem ranked_4657 : prime 630 = 4657 := by
  apply prime_at_of_count (by decide +kernel)
  exact (primePrefix_correct (n := 4657) (by decide)).trans (by decide +kernel)

private theorem ranked_5101 : prime 682 = 5101 := by
  apply prime_at_of_count (by decide +kernel)
  exact (primePrefix_correct (n := 5101) (by decide)).trans (by decide +kernel)

private theorem ranked_5171 : prime 689 = 5171 := by
  apply prime_at_of_count (by decide +kernel)
  exact (primePrefix_correct (n := 5171) (by decide)).trans (by decide +kernel)

private theorem ranked_5693 : prime 750 = 5693 := by
  apply prime_at_of_count (by decide +kernel)
  exact (primePrefix_correct (n := 5693) (by decide)).trans (by decide +kernel)

private theorem ranked_5939 : prime 780 = 5939 := by
  apply prime_at_of_count (by decide +kernel)
  exact (primePrefix_correct (n := 5939) (by decide)).trans (by decide +kernel)

private theorem ranked_5981 : prime 782 = 5981 := by
  apply prime_at_of_count (by decide +kernel)
  exact (primePrefix_correct (n := 5981) (by decide)).trans (by decide +kernel)

private theorem ranked_5987 : prime 783 = 5987 := by
  apply prime_at_of_count (by decide +kernel)
  exact (primePrefix_correct (n := 5987) (by decide)).trans (by decide +kernel)

private theorem ranked_6359 : prime 828 = 6359 := by
  apply prime_at_of_count (by decide +kernel)
  exact (primePrefix_correct (n := 6359) (by decide)).trans (by decide +kernel)

private theorem ranked_6427 : prime 836 = 6427 := by
  apply prime_at_of_count (by decide +kernel)
  exact (primePrefix_correct (n := 6427) (by decide)).trans (by decide +kernel)

private theorem ranked_6473 : prime 840 = 6473 := by
  apply prime_at_of_count (by decide +kernel)
  exact (primePrefix_correct (n := 6473) (by decide)).trans (by decide +kernel)

private theorem ranked_6619 : prime 855 = 6619 := by
  apply prime_at_of_count (by decide +kernel)
  exact (primePrefix_correct (n := 6619) (by decide)).trans (by decide +kernel)

private theorem ranked_6701 : prime 864 = 6701 := by
  apply prime_at_of_count (by decide +kernel)
  exact (primePrefix_correct (n := 6701) (by decide)).trans (by decide +kernel)

private theorem ranked_6857 : prime 882 = 6857 := by
  apply prime_at_of_count (by decide +kernel)
  exact (primePrefix_correct (n := 6857) (by decide)).trans (by decide +kernel)

private theorem ranked_7019 : prime 903 = 7019 := by
  apply prime_at_of_count (by decide +kernel)
  exact (primePrefix_correct (n := 7019) (by decide)).trans (by decide +kernel)

private theorem ranked_7229 : prime 924 = 7229 := by
  apply prime_at_of_count (by decide +kernel)
  exact (primePrefix_correct (n := 7229) (by decide)).trans (by decide +kernel)

private theorem ranked_7829 : prime 990 = 7829 := by
  apply prime_at_of_count (by decide +kernel)
  exact (primePrefix_correct (n := 7829) (by decide)).trans (by decide +kernel)

private theorem ranked_7937 : prime 1003 = 7937 := by
  apply prime_at_of_count (by decide +kernel)
  exact (primePrefix_correct (n := 7937) (by decide)).trans (by decide +kernel)

private theorem ranked_8521 : prime 1062 = 8521 := by
  apply prime_at_of_count (by decide +kernel)
  exact (primePrefix_correct (n := 8521) (by decide)).trans (by decide +kernel)

private theorem ranked_8971 : prime 1116 = 8971 := by
  apply prime_at_of_count (by decide +kernel)
  exact (primePrefix_correct (n := 8971) (by decide)).trans (by decide +kernel)

private theorem ranked_9871 : prime 1218 = 9871 := by
  apply prime_at_of_count (by decide +kernel)
  exact (primePrefix_correct (n := 9871) (by decide)).trans (by decide +kernel)

private theorem ranked_10627 : prime 1296 = 10627 := by
  apply prime_at_of_count (by decide +kernel)
  exact (primePrefix_correct (n := 10627) (by decide)).trans (by decide +kernel)

private theorem ranked_11149 : prime 1350 = 11149 := by
  apply prime_at_of_count (by decide +kernel)
  exact (primePrefix_correct (n := 11149) (by decide)).trans (by decide +kernel)

private theorem ranked_11657 : prime 1400 = 11657 := by
  apply prime_at_of_count (by decide +kernel)
  exact (primePrefix_correct (n := 11657) (by decide)).trans (by decide +kernel)

private theorem ranked_11717 : prime 1406 = 11717 := by
  apply prime_at_of_count (by decide +kernel)
  exact (primePrefix_correct (n := 11717) (by decide)).trans (by decide +kernel)

private theorem ranked_13499 : prime 1600 = 13499 := by
  apply prime_at_of_count (by decide +kernel)
  exact (primePrefix_correct (n := 13499) (by decide)).trans (by decide +kernel)

private theorem ranked_15607 : prime 1820 = 15607 := by
  apply prime_at_of_count (by decide +kernel)
  exact (primePrefix_correct (n := 15607) (by decide)).trans (by decide +kernel)

private theorem ranked_17669 : prime 2030 = 17669 := by
  apply prime_at_of_count (by decide +kernel)
  exact (primePrefix_correct (n := 17669) (by decide)).trans (by decide +kernel)

private theorem ranked_17783 : prime 2040 = 17783 := by
  apply prime_at_of_count (by decide +kernel)
  exact (primePrefix_correct (n := 17783) (by decide)).trans (by decide +kernel)

private theorem ranked_18133 : prime 2079 = 18133 := by
  apply prime_at_of_count (by decide +kernel)
  exact (primePrefix_correct (n := 18133) (by decide)).trans (by decide +kernel)

private theorem ranked_19661 : prime 2226 = 19661 := by
  apply prime_at_of_count (by decide +kernel)
  exact (primePrefix_correct (n := 19661) (by decide)).trans (by decide +kernel)

private theorem ranked_19949 : prime 2255 = 19949 := by
  apply prime_at_of_count (by decide +kernel)
  exact (primePrefix_correct (n := 19949) (by decide)).trans (by decide +kernel)

private theorem ranked_20747 : prime 2336 = 20747 := by
  apply prime_at_of_count (by decide +kernel)
  exact (primePrefix_correct (n := 20747) (by decide)).trans (by decide +kernel)

private theorem ranked_22901 : prime 2556 = 22901 := by
  apply prime_at_of_count (by decide +kernel)
  exact (primePrefix_correct (n := 22901) (by decide)).trans (by decide +kernel)

private theorem ranked_23567 : prime 2622 = 23567 := by
  apply prime_at_of_count (by decide +kernel)
  exact (primePrefix_correct (n := 23567) (by decide)).trans (by decide +kernel)

private theorem ranked_29173 : prime 3171 = 29173 := by
  apply prime_at_of_count (by decide +kernel)
  exact (primePrefix_correct (n := 29173) (by decide)).trans (by decide +kernel)

private theorem ranked_30047 : prime 3249 = 30047 := by
  apply prime_at_of_count (by decide +kernel)
  exact (primePrefix_correct (n := 30047) (by decide)).trans (by decide +kernel)

private theorem ranked_30469 : prime 3290 = 30469 := by
  apply prime_at_of_count (by decide +kernel)
  exact (primePrefix_correct (n := 30469) (by decide)).trans (by decide +kernel)

private theorem ranked_33377 : prime 3575 = 33377 := by
  apply prime_at_of_count (by decide +kernel)
  exact (primePrefix_correct (n := 33377) (by decide)).trans (by decide +kernel)

private theorem ranked_37397 : prime 3960 = 37397 := by
  apply prime_at_of_count (by decide +kernel)
  exact (primePrefix_correct (n := 37397) (by decide)).trans (by decide +kernel)

private theorem ranked_39113 : prime 4118 = 39113 := by
  apply prime_at_of_count (by decide +kernel)
  exact (primePrefix_correct (n := 39113) (by decide)).trans (by decide +kernel)

private theorem ranked_41621 : prime 4354 = 41621 := by
  apply prime_at_of_count (by decide +kernel)
  exact (primePrefix_correct (n := 41621) (by decide)).trans (by decide +kernel)

private theorem ranked_41849 : prime 4374 = 41849 := by
  apply prime_at_of_count (by decide +kernel)
  exact (primePrefix_correct (n := 41849) (by decide)).trans (by decide +kernel)

private theorem ranked_45887 : prime 4753 = 45887 := by
  apply prime_at_of_count (by decide +kernel)
  exact (primePrefix_correct (n := 45887) (by decide)).trans (by decide +kernel)

private theorem ranked_48611 : prime 5000 = 48611 := by
  apply prime_at_of_count (by decide +kernel)
  exact (primePrefix_correct (n := 48611) (by decide)).trans (by decide +kernel)

private theorem ranked_49927 : prime 5126 = 49927 := by
  apply prime_at_of_count (by decide +kernel)
  exact (primePrefix_correct (n := 49927) (by decide)).trans (by decide +kernel)

private theorem ranked_52391 : prime 5355 = 52391 := by
  apply prime_at_of_count (by decide +kernel)
  exact (primePrefix_correct (n := 52391) (by decide)).trans (by decide +kernel)

private theorem ranked_59183 : prime 5984 = 59183 := by
  apply prime_at_of_count (by decide +kernel)
  exact (primePrefix_correct (n := 59183) (by decide)).trans (by decide +kernel)

private theorem ranked_69493 : prime 6900 = 69493 := by
  apply prime_at_of_count (by decide +kernel)
  exact (primePrefix_correct (n := 69493) (by decide)).trans (by decide +kernel)

private theorem ranked_74611 : prime 7360 = 74611 := by
  apply prime_at_of_count (by decide +kernel)
  exact (primePrefix_correct (n := 74611) (by decide)).trans (by decide +kernel)

private theorem ranked_75611 : prime 7448 = 75611 := by
  apply prime_at_of_count (by decide +kernel)
  exact (primePrefix_correct (n := 75611) (by decide)).trans (by decide +kernel)

private theorem ranked_76243 : prime 7503 = 76243 := by
  apply prime_at_of_count (by decide +kernel)
  exact (primePrefix_correct (n := 76243) (by decide)).trans (by decide +kernel)

private theorem ranked_85601 : prime 8330 = 85601 := by
  apply prime_at_of_count (by decide +kernel)
  exact (primePrefix_correct (n := 85601) (by decide)).trans (by decide +kernel)

private theorem ranked_86837 : prime 8436 = 86837 := by
  apply prime_at_of_count (by decide +kernel)
  exact (primePrefix_correct (n := 86837) (by decide)).trans (by decide +kernel)

private theorem ranked_92243 : prime 8910 = 92243 := by
  apply prime_at_of_count (by decide +kernel)
  exact (primePrefix_correct (n := 92243) (by decide)).trans (by decide +kernel)

private theorem ranked_94613 : prime 9126 = 94613 := by
  apply prime_at_of_count (by decide +kernel)
  exact (primePrefix_correct (n := 94613) (by decide)).trans (by decide +kernel)

private theorem ranked_118927 : prime 11211 = 118927 := by
  apply prime_at_of_count (by decide +kernel)
  exact (primePrefix_correct (n := 118927) (by decide)).trans (by decide +kernel)

private theorem ranked_125683 : prime 11792 = 125683 := by
  apply prime_at_of_count (by decide +kernel)
  exact (primePrefix_correct (n := 125683) (by decide)).trans (by decide +kernel)

private theorem ranked_126011 : prime 11820 = 126011 := by
  apply prime_at_of_count (by decide +kernel)
  exact (primePrefix_correct (n := 126011) (by decide)).trans (by decide +kernel)

private theorem ranked_137699 : prime 12816 = 137699 := by
  apply prime_at_of_count (by decide +kernel)
  exact (primePrefix_correct (n := 137699) (by decide)).trans (by decide +kernel)

private theorem ranked_144271 : prime 13363 = 144271 := by
  apply prime_at_of_count (by decide +kernel)
  exact (primePrefix_correct (n := 144271) (by decide)).trans (by decide +kernel)

private theorem ranked_151153 : prime 13944 = 151153 := by
  apply prime_at_of_count (by decide +kernel)
  exact (primePrefix_correct (n := 151153) (by decide)).trans (by decide +kernel)

private theorem ranked_168071 : prime 15344 = 168071 := by
  apply prime_at_of_count (by decide +kernel)
  exact (primePrefix_correct (n := 168071) (by decide)).trans (by decide +kernel)

private theorem ranked_175937 : prime 15984 = 175937 := by
  apply prime_at_of_count (by decide +kernel)
  exact (primePrefix_correct (n := 175937) (by decide)).trans (by decide +kernel)

private theorem ranked_219187 : prime 19544 = 219187 := by
  exact at_large smallPi_correct 86 219187 19544
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem ranked_260747 : prime 22893 = 260747 := by
  exact at_large smallPi_correct 92 260747 22893
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem ranked_266177 : prime 23329 = 266177 := by
  exact at_large smallPi_correct 92 266177 23329
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem ranked_267569 : prime 23445 = 267569 := by
  exact at_large smallPi_correct 92 267569 23445
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem ranked_304009 : prime 26322 = 304009 := by
  exact at_large smallPi_correct 96 304009 26322
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem ranked_412589 : prime 34816 = 412589 := by
  exact at_large smallPi_correct 111 412589 34816
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem ranked_620777 : prime 50674 = 620777 := by
  exact at_large smallPi_correct 133 620777 50674
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem ranked_645083 : prime 52456 = 645083 := by
  exact at_large smallPi_correct 134 645083 52456
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem ranked_666529 : prime 54060 = 666529 := by
  exact at_large smallPi_correct 136 666529 54060
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem ranked_731447 : prime 58890 = 731447 := by
  exact at_large smallPi_correct 142 731447 58890
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem ranked_773501 : prime 61992 = 773501 := by
  exact at_large smallPi_correct 146 773501 61992
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem ranked_817757 : prime 65250 = 817757 := by
  exact at_large smallPi_correct 149 817757 65250
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem ranked_892667 : prime 70752 = 892667 := by
  exact at_large smallPi_correct 155 892667 70752
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem ranked_1127177 : prime 87672 = 1127177 := by
  exact at_large smallPi_correct 173 1127177 87672
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem ranked_1340627 : prime 102899 = 1340627 := by
  exact at_large smallPi_correct 186 1340627 102899
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem ranked_1347527 : prime 103385 = 1347527 := by
  exact at_large smallPi_correct 186 1347527 103385
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem ranked_1483637 : prime 113012 = 1483637 := by
  exact at_large smallPi_correct 194 1483637 113012
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem ranked_1683497 : prime 126990 = 1683497 := by
  exact at_large smallPi_correct 206 1683497 126990
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem ranked_1849319 : prime 138499 = 1849319 := by
  exact at_large smallPi_correct 212 1849319 138499
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem ranked_2129627 : prime 157857 = 2129627 := by
  exact at_large smallPi_correct 227 2129627 157857
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem ranked_2369819 : prime 174240 = 2369819 := by
  exact at_large smallPi_correct 237 2369819 174240
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem ranked_2650829 : prime 193315 = 2650829 := by
  exact at_large smallPi_correct 253 2650829 193315
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem ranked_2675039 : prime 194938 = 2675039 := by
  exact at_large smallPi_correct 253 2675039 194938
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem ranked_3379289 : prime 242164 = 3379289 := by
  exact at_large smallPi_correct 277 3379289 242164
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem ranked_3810269 : prime 270664 = 3810269 := by
  exact at_large smallPi_correct 292 3810269 270664
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem ranked_3944231 : prime 279532 = 3944231 := by
  exact at_large smallPi_correct 294 3944231 279532
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem ranked_3973691 : prime 281448 = 3973691 := by
  exact at_large smallPi_correct 296 3973691 281448
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem ranked_4537571 : prime 318360 = 4537571 := by
  exact at_large smallPi_correct 315 4537571 318360
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem ranked_6015017 : prime 413832 = 6015017 := by
  exact at_large smallPi_correct 358 6015017 413832
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem ranked_6428957 : prime 440249 = 6428957 := by
  exact at_large smallPi_correct 365 6428957 440249
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem ranked_7648931 : prime 517671 = 7648931 := by
  exact at_large smallPi_correct 397 7648931 517671
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem ranked_7752971 : prime 524224 = 7752971 := by
  exact at_large smallPi_correct 399 7752971 524224
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem ranked_7806257 : prime 527555 = 7806257 := by
  exact at_large smallPi_correct 401 7806257 527555
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem ranked_8895839 : prime 595960 = 8895839 := by
  exact at_large smallPi_correct 424 8895839 595960
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem ranked_8929631 : prime 598094 = 8929631 := by
  exact at_large smallPi_correct 424 8929631 598094
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem ranked_10416347 : prime 690410 = 10416347 := by
  exact at_large smallPi_correct 451 10416347 690410
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem ranked_13806887 : prime 898363 = 13806887 := by
  exact at_large smallPi_correct 513 13806887 898363
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem ranked_14310557 : prime 928935 = 14310557 := by
  exact at_large smallPi_correct 521 14310557 928935
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem ranked_17534729 : prime 1123470 = 17534729 := by
  exact at_large smallPi_correct 569 17534729 1123470
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem ranked_18554747 : prime 1184422 = 18554747 := by
  exact at_large smallPi_correct 585 18554747 1184422
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem ranked_18671537 : prime 1191474 = 18671537 := by
  exact at_large smallPi_correct 585 18671537 1191474
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem ranked_20305541 : prime 1288737 = 20305541 := by
  exact at_large smallPi_correct 605 20305541 1288737
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem ranked_25860797 : prime 1616355 = 25860797 := by
  exact at_large smallPi_correct 674 25860797 1616355
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem ranked_26347247 : prime 1644797 = 26347247 := by
  exact at_large smallPi_correct 680 26347247 1644797
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem ranked_27785969 : prime 1728980 = 27785969 := by
  exact at_large smallPi_correct 693 27785969 1728980
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem ranked_28361147 : prime 1762512 = 28361147 := by
  exact at_large smallPi_correct 700 28361147 1762512
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem ranked_30515897 : prime 1887840 = 30515897 := by
  exact at_large smallPi_correct 725 30515897 1887840
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem ranked_30617891 : prime 1893825 = 30617891 := by
  exact at_large smallPi_correct 727 30617891 1893825
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem ranked_30824681 : prime 1905840 = 30824681 := by
  exact at_large smallPi_correct 727 30824681 1905840
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem ranked_31998557 : prime 1973720 = 31998557 := by
  exact at_large smallPi_correct 739 31998557 1973720
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem ranked_32609327 : prime 2009095 = 32609327 := by
  exact at_large smallPi_correct 746 32609327 2009095
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem ranked_35409089 : prime 2170320 = 35409089 := by
  exact at_large smallPi_correct 775 35409089 2170320
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem ranked_41601071 : prime 2524962 = 41601071 := by
  exact at_large smallPi_correct 832 41601071 2524962
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem ranked_45761069 : prime 2761542 = 45761069 := by
  exact at_large smallPi_correct 866 45761069 2761542
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem ranked_47645681 : prime 2868155 = 47645681 := by
  exact at_large smallPi_correct 882 47645681 2868155
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem ranked_50816627 : prime 3047172 = 50816627 := by
  exact at_large smallPi_correct 908 50816627 3047172
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem ranked_65449247 : prime 3865512 = 65449247 := by
  exact at_large smallPi_correct 1012 65449247 3865512
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem ranked_66613289 : prime 3930340 = 66613289 := by
  exact at_large smallPi_correct 1019 66613289 3930340
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem ranked_68536547 : prime 4037022 = 68536547 := by
  exact at_large smallPi_correct 1033 68536547 4037022
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem ranked_72430157 : prime 4252584 = 72430157 := by
  exact at_large smallPi_correct 1055 72430157 4252584
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem ranked_86192441 : prime 5009004 = 86192441 := by
  exact at_large smallPi_correct 1145 86192441 5009004
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem ranked_101667029 : prime 5851889 = 101667029 := by
  exact at_large smallPi_correct 1232 101667029 5851889
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem ranked_127987787 : prime 7270366 = 127987787 := by
  exact at_large smallPi_correct 1362 127987787 7270366
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem ranked_128315177 : prime 7287872 = 128315177 := by
  exact at_large smallPi_correct 1364 128315177 7287872
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem ranked_134361629 : prime 7611296 = 134361629 := by
  exact at_large smallPi_correct 1389 134361629 7611296
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem ranked_138074411 : prime 7809460 = 138074411 := by
  exact at_large smallPi_correct 1404 138074411 7809460
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem ranked_145499897 : prime 8205120 = 145499897 := by
  exact at_large smallPi_correct 1439 145499897 8205120
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem ranked_149862551 : prime 8437113 = 149862551 := by
  exact at_large smallPi_correct 1458 149862551 8437113
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem ranked_153324671 : prime 8620703 = 153324671 := by
  exact at_large smallPi_correct 1473 153324671 8620703
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem ranked_221057231 : prime 12177525 = 221057231 := by
  exact at_large smallPi_correct 1736 221057231 12177525
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem ranked_224620271 : prime 12363148 = 224620271 := by
  exact at_large smallPi_correct 1749 224620271 12363148
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem ranked_227803907 : prime 12528435 = 227803907 := by
  exact at_large smallPi_correct 1758 227803907 12528435
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem ranked_258678281 : prime 14127728 = 258678281 := by
  exact at_large smallPi_correct 1866 258678281 14127728
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The 86 positive indices from the accepted finite reduction. -/
theorem solution86 : OMA.R_oeis_a257926_R1.H1 := by
  intro n hn hm
  interval_cases n
  · refine ⟨6, 2, 3, by decide, by decide, by decide, ?_⟩
    change prime 6 + 2 = prime 2 * prime 3
    rw [ranked_13, ranked_3, ranked_5]
  · refine ⟨4, 1, 2, by decide, by decide, by decide, ?_⟩
    change prime 8 + 2 = prime 2 * prime 4
    rw [ranked_19, ranked_3, ranked_7]
  · refine ⟨10, 1, 3, by decide, by decide, by decide, ?_⟩
    change prime 30 + 2 = prime 3 * prime 9
    rw [ranked_113, ranked_5, ranked_23]
  · refine ⟨8, 1, 2, by decide, by decide, by decide, ?_⟩
    change prime 32 + 2 = prime 4 * prime 8
    rw [ranked_131, ranked_7, ranked_19]
  · refine ⟨451, 4, 12, by decide, by decide, by decide, ?_⟩
    change prime 2255 + 2 = prime 20 * prime 60
    rw [ranked_19949, ranked_71, ranked_281]
  · refine ⟨426, 2, 19, by decide, by decide, by decide, ?_⟩
    change prime 2556 + 2 = prime 12 * prime 114
    rw [ranked_22901, ranked_37, ranked_619]
  · refine ⟨622, 4, 11, by decide, by decide, by decide, ?_⟩
    change prime 4354 + 2 = prime 28 * prime 77
    rw [ranked_41621, ranked_107, ranked_389]
  · refine ⟨175, 3, 4, by decide, by decide, by decide, ?_⟩
    change prime 1400 + 2 = prime 24 * prime 32
    rw [ranked_11657, ranked_89, ranked_131]
  · refine ⟨1424, 1, 87, by decide, by decide, by decide, ?_⟩
    change prime 12816 + 2 = prime 9 * prime 783
    rw [ranked_137699, ranked_23, ranked_5987]
  · refine ⟨500, 4, 6, by decide, by decide, by decide, ?_⟩
    change prime 5000 + 2 = prime 40 * prime 60
    rw [ranked_48611, ranked_173, ranked_281]
  · refine ⟨33, 1, 2, by decide, by decide, by decide, ?_⟩
    change prime 363 + 2 = prime 11 * prime 22
    rw [ranked_2447, ranked_31, ranked_79]
  · refine ⟨703, 1, 29, by decide, by decide, by decide, ?_⟩
    change prime 8436 + 2 = prime 12 * prime 348
    rw [ranked_86837, ranked_37, ranked_2347]
  · refine ⟨1761, 4, 14, by decide, by decide, by decide, ?_⟩
    change prime 22893 + 2 = prime 52 * prime 182
    rw [ranked_260747, ranked_239, ranked_1091]
  · refine ⟨4428, 2, 66, by decide, by decide, by decide, ?_⟩
    change prime 61992 + 2 = prime 28 * prime 924
    rw [ranked_773501, ranked_107, ranked_7229]
  · refine ⟨1563, 1, 50, by decide, by decide, by decide, ?_⟩
    change prime 23445 + 2 = prime 15 * prime 750
    rw [ranked_267569, ranked_47, ranked_5693]
  · refine ⟨959, 2, 13, by decide, by decide, by decide, ?_⟩
    change prime 15344 + 2 = prime 32 * prime 208
    rw [ranked_168071, ranked_131, ranked_1283]
  · refine ⟨8147, 3, 59, by decide, by decide, by decide, ?_⟩
    change prime 138499 + 2 = prime 51 * prime 1003
    rw [ranked_1849319, ranked_233, ranked_7937]
  · refine ⟨7055, 2, 75, by decide, by decide, by decide, ?_⟩
    change prime 126990 + 2 = prime 36 * prime 1350
    rw [ranked_1683497, ranked_151, ranked_11149]
  · refine ⟨5948, 10, 11, by decide, by decide, by decide, ?_⟩
    change prime 113012 + 2 = prime 190 * prime 209
    rw [ranked_1483637, ranked_1151, ranked_1289]
  · refine ⟨250, 2, 3, by decide, by decide, by decide, ?_⟩
    change prime 5000 + 2 = prime 40 * prime 60
    rw [ranked_48611, ranked_173, ranked_281]
  · refine ⟨7517, 1, 151, by decide, by decide, by decide, ?_⟩
    change prime 157857 + 2 = prime 21 * prime 3171
    rw [ranked_2129627, ranked_73, ranked_29173]
  · refine ⟨12706, 1, 233, by decide, by decide, by decide, ?_⟩
    change prime 279532 + 2 = prime 22 * prime 5126
    rw [ranked_3944231, ranked_79, ranked_49927]
  · refine ⟨8405, 5, 25, by decide, by decide, by decide, ?_⟩
    change prime 193315 + 2 = prime 115 * prime 575
    rw [ranked_2650829, ranked_631, ranked_4201]
  · refine ⟨2948, 2, 23, by decide, by decide, by decide, ?_⟩
    change prime 70752 + 2 = prime 48 * prime 552
    rw [ranked_892667, ranked_223, ranked_4003]
  · refine ⟨2610, 2, 20, by decide, by decide, by decide, ?_⟩
    change prime 65250 + 2 = prime 50 * prime 500
    rw [ranked_817757, ranked_229, ranked_3571]
  · refine ⟨1949, 4, 7, by decide, by decide, by decide, ?_⟩
    change prime 50674 + 2 = prime 104 * prime 182
    rw [ranked_620777, ranked_569, ranked_1091]
  · refine ⟨10424, 4, 32, by decide, by decide, by decide, ?_⟩
    change prime 281448 + 2 = prime 108 * prime 864
    rw [ranked_3973691, ranked_593, ranked_6701]
  · refine ⟨2214, 1, 33, by decide, by decide, by decide, ?_⟩
    change prime 61992 + 2 = prime 28 * prime 924
    rw [ranked_773501, ranked_107, ranked_7229]
  · refine ⟨6722, 2, 42, by decide, by decide, by decide, ?_⟩
    change prime 194938 + 2 = prime 58 * prime 1218
    rw [ranked_2675039, ranked_271, ranked_9871]
  · refine ⟨1963, 1, 28, by decide, by decide, by decide, ?_⟩
    change prime 58890 + 2 = prime 30 * prime 840
    rw [ranked_731447, ranked_113, ranked_6473]
  · refine ⟨3335, 3, 13, by decide, by decide, by decide, ?_⟩
    change prime 103385 + 2 = prime 93 * prime 403
    rw [ranked_1347527, ranked_487, ranked_2767]
  · refine ⟨16382, 1, 187, by decide, by decide, by decide, ?_⟩
    change prime 524224 + 2 = prime 32 * prime 5984
    rw [ranked_7752971, ranked_131, ranked_59183]
  · refine ⟨15687, 5, 30, by decide, by decide, by decide, ?_⟩
    change prime 517671 + 2 = prime 165 * prime 990
    rw [ranked_7648931, ranked_977, ranked_7829]
  · refine ⟨17591, 7, 23, by decide, by decide, by decide, ?_⟩
    change prime 598094 + 2 = prime 238 * prime 782
    rw [ranked_8929631, ranked_1493, ranked_5981]
  · refine ⟨15073, 1, 153, by decide, by decide, by decide, ?_⟩
    change prime 527555 + 2 = prime 35 * prime 5355
    rw [ranked_7806257, ranked_149, ranked_52391]
  · refine ⟨7818, 3, 24, by decide, by decide, by decide, ?_⟩
    change prime 281448 + 2 = prime 108 * prime 864
    rw [ranked_3973691, ranked_593, ranked_6701]
  · refine ⟨32202, 1, 303, by decide, by decide, by decide, ?_⟩
    change prime 1191474 + 2 = prime 37 * prime 11211
    rw [ranked_18671537, ranked_157, ranked_118927]
  · refine ⟨31169, 11, 22, by decide, by decide, by decide, ?_⟩
    change prime 1184422 + 2 = prime 418 * prime 836
    rw [ranked_18554747, ranked_2887, ranked_6427]
  · refine ⟨2248, 3, 7, by decide, by decide, by decide, ?_⟩
    change prime 87672 + 2 = prime 117 * prime 273
    rw [ranked_1127177, ranked_643, ranked_1753]
  · refine ⟨14899, 3, 40, by decide, by decide, by decide, ?_⟩
    change prime 595960 + 2 = prime 120 * prime 1600
    rw [ranked_8895839, ranked_659, ranked_13499]
  · refine ⟨69955, 1, 569, by decide, by decide, by decide, ?_⟩
    change prime 2868155 + 2 = prime 41 * prime 23329
    rw [ranked_47645681, ranked_179, ranked_266177]
  · refine ⟨7580, 3, 20, by decide, by decide, by decide, ?_⟩
    change prime 318360 + 2 = prime 126 * prime 840
    rw [ranked_4537571, ranked_701, ranked_6473]
  · refine ⟨2393, 1, 21, by decide, by decide, by decide, ?_⟩
    change prime 102899 + 2 = prime 43 * prime 903
    rw [ranked_1340627, ranked_191, ranked_7019]
  · refine ⟨39295, 3, 90, by decide, by decide, by decide, ?_⟩
    change prime 1728980 + 2 = prime 132 * prime 3960
    rw [ranked_27785969, ranked_743, ranked_37397]
  · refine ⟨42352, 14, 19, by decide, by decide, by decide, ?_⟩
    change prime 1905840 + 2 = prime 630 * prime 855
    rw [ranked_30824681, ranked_4657, ranked_6619]
  · refine ⟨5884, 6, 7, by decide, by decide, by decide, ?_⟩
    change prime 270664 + 2 = prime 276 * prime 322
    rw [ranked_3810269, ranked_1783, ranked_2137]
  · refine ⟨9367, 1, 70, by decide, by decide, by decide, ?_⟩
    change prime 440249 + 2 = prime 47 * prime 3290
    rw [ranked_6428957, ranked_211, ranked_30469]
  · refine ⟨3630, 1, 27, by decide, by decide, by decide, ?_⟩
    change prime 174240 + 2 = prime 48 * prime 1296
    rw [ranked_2369819, ranked_223, ranked_10627]
  · refine ⟨14090, 1, 97, by decide, by decide, by decide, ?_⟩
    change prime 690410 + 2 = prime 49 * prime 4753
    rw [ranked_10416347, ranked_227, ranked_45887]
  · refine ⟨1305, 1, 10, by decide, by decide, by decide, ?_⟩
    change prime 65250 + 2 = prime 50 * prime 500
    rw [ranked_817757, ranked_229, ranked_3571]
  · refine ⟨83384, 11, 40, by decide, by decide, by decide, ?_⟩
    change prime 4252584 + 2 = prime 561 * prime 2040
    rw [ranked_72430157, ranked_4073, ranked_17783]
  · refine ⟨4657, 2, 15, by decide, by decide, by decide, ?_⟩
    change prime 242164 + 2 = prime 104 * prime 780
    rw [ranked_3379289, ranked_569, ranked_5939]
  · refine ⟨110413, 13, 42, by decide, by decide, by decide, ?_⟩
    change prime 5851889 + 2 = prime 689 * prime 2226
    rw [ranked_101667029, ranked_5171, ranked_19661]
  · refine ⟨5212, 2, 16, by decide, by decide, by decide, ?_⟩
    change prime 281448 + 2 = prime 108 * prime 864
    rw [ranked_3973691, ranked_593, ranked_6701]
  · refine ⟨36529, 3, 65, by decide, by decide, by decide, ?_⟩
    change prime 2009095 + 2 = prime 165 * prime 3575
    rw [ranked_32609327, ranked_977, ranked_33377]
  · refine ⟨135916, 2, 349, by decide, by decide, by decide, ?_⟩
    change prime 7611296 + 2 = prime 112 * prime 19544
    rw [ranked_134361629, ranked_613, ranked_219187]
  · refine ⟨33225, 3, 57, by decide, by decide, by decide, ?_⟩
    change prime 1893825 + 2 = prime 171 * prime 3249
    rw [ranked_30617891, ranked_1019, ranked_30047]
  · refine ⟨3361, 1, 21, by decide, by decide, by decide, ?_⟩
    change prime 194938 + 2 = prime 58 * prime 1218
    rw [ranked_2675039, ranked_271, ranked_9871]
  · refine ⟨21843, 6, 18, by decide, by decide, by decide, ?_⟩
    change prime 1288737 + 2 = prime 354 * prime 1062
    rw [ranked_20305541, ranked_2383, ranked_8521]
  · refine ⟨36172, 1, 197, by decide, by decide, by decide, ?_⟩
    change prime 2170320 + 2 = prime 60 * prime 11820
    rw [ranked_35409089, ranked_281, ranked_126011]
  · refine ⟨141323, 5, 123, by decide, by decide, by decide, ?_⟩
    change prime 8620703 + 2 = prime 305 * prime 7503
    rw [ranked_153324671, ranked_2011, ranked_76243]
  · refine ⟨44541, 11, 18, by decide, by decide, by decide, ?_⟩
    change prime 2761542 + 2 = prime 682 * prime 1116
    rw [ranked_45761069, ranked_5101, ranked_8971]
  · refine ⟨14745, 5, 14, by decide, by decide, by decide, ?_⟩
    change prime 928935 + 2 = prime 315 * prime 882
    rw [ranked_14310557, ranked_2087, ranked_6857]
  · refine ⟨113873, 1, 544, by decide, by decide, by decide, ?_⟩
    change prime 7287872 + 2 = prime 64 * prime 34816
    rw [ranked_128315177, ranked_311, ranked_412589]
  · refine ⟨24867, 4, 28, by decide, by decide, by decide, ?_⟩
    change prime 1616355 + 2 = prime 260 * prime 1820
    rw [ranked_25860797, ranked_1657, ranked_15607]
  · refine ⟨61167, 2, 135, by decide, by decide, by decide, ?_⟩
    change prime 4037022 + 2 = prime 132 * prime 8910
    rw [ranked_68536547, ranked_743, ranked_92243]
  · refine ⟨37686, 1, 176, by decide, by decide, by decide, ?_⟩
    change prime 2524962 + 2 = prime 67 * prime 11792
    rw [ranked_41601071, ranked_331, ranked_125683]
  · refine ⟨181811, 1, 795, by decide, by decide, by decide, ?_⟩
    change prime 12363148 + 2 = prime 68 * prime 54060
    rw [ranked_224620271, ranked_337, ranked_666529]
  · refine ⟨122277, 12, 38, by decide, by decide, by decide, ?_⟩
    change prime 8437113 + 2 = prime 828 * prime 2622
    rw [ranked_149862551, ranked_6359, ranked_23567]
  · refine ⟨28196, 4, 29, by decide, by decide, by decide, ?_⟩
    change prime 1973720 + 2 = prime 280 * prime 2030
    rw [ranked_31998557, ranked_1811, ranked_17669]
  · refine ⟨12653, 1, 58, by decide, by decide, by decide, ?_⟩
    change prime 898363 + 2 = prime 71 * prime 4118
    rw [ranked_13806887, ranked_353, ranked_39113]
  · refine ⟨113960, 2, 222, by decide, by decide, by decide, ?_⟩
    change prime 8205120 + 2 = prime 144 * prime 15984
    rw [ranked_145499897, ranked_827, ranked_175937]
  · refine ⟨24144, 3, 32, by decide, by decide, by decide, ?_⟩
    change prime 1762512 + 2 = prime 219 * prime 2336
    rw [ranked_28361147, ranked_1367, ranked_20747]
  · refine ⟨41178, 8, 19, by decide, by decide, by decide, ?_⟩
    change prime 3047172 + 2 = prime 592 * prime 1406
    rw [ranked_50816627, ranked_4337, ranked_11717]
  · refine ⟨162367, 6, 92, by decide, by decide, by decide, ?_⟩
    change prime 12177525 + 2 = prime 450 * prime 6900
    rw [ranked_221057231, ranked_3181, ranked_69493]
  · refine ⟨51715, 2, 98, by decide, by decide, by decide, ?_⟩
    change prime 3930340 + 2 = prime 152 * prime 7448
    rw [ranked_66613289, ranked_881, ranked_75611]
  · refine ⟨21361, 3, 27, by decide, by decide, by decide, ?_⟩
    change prime 1644797 + 2 = prime 231 * prime 2079
    rw [ranked_26347247, ranked_1453, ranked_18133]
  · refine ⟨64218, 2, 117, by decide, by decide, by decide, ?_⟩
    change prime 5009004 + 2 = prime 156 * prime 9126
    rw [ranked_86192441, ranked_911, ranked_94613]
  · refine ⟨178832, 1, 664, by decide, by decide, by decide, ?_⟩
    change prime 14127728 + 2 = prime 79 * prime 52456
    rw [ranked_258678281, ranked_401, ranked_645083]
  · refine ⟨23598, 1, 92, by decide, by decide, by decide, ?_⟩
    change prime 1887840 + 2 = prime 80 * prime 7360
    rw [ranked_30515897, ranked_409, ranked_74611]
  · refine ⟨13870, 1, 54, by decide, by decide, by decide, ?_⟩
    change prime 1123470 + 2 = prime 81 * prime 4374
    rw [ranked_17534729, ranked_419, ranked_41849]
  · refine ⟨88663, 1, 321, by decide, by decide, by decide, ?_⟩
    change prime 7270366 + 2 = prime 82 * prime 26322
    rw [ranked_127987787, ranked_421, ranked_304009]
  · refine ⟨150945, 3, 161, by decide, by decide, by decide, ?_⟩
    change prime 12528435 + 2 = prime 249 * prime 13363
    rw [ranked_227803907, ranked_1579, ranked_144271]
  · refine ⟨46018, 1, 166, by decide, by decide, by decide, ?_⟩
    change prime 3865512 + 2 = prime 84 * prime 13944
    rw [ranked_65449247, ranked_433, ranked_151153]
  · refine ⟨91876, 3, 98, by decide, by decide, by decide, ?_⟩
    change prime 7809460 + 2 = prime 255 * prime 8330
    rw [ranked_138074411, ranked_1613, ranked_85601]
  · refine ⟨4812, 3, 6, by decide, by decide, by decide, ?_⟩
    change prime 413832 + 2 = prime 258 * prime 516
    rw [ranked_6015017, ranked_1627, ranked_3697]

end A257926Finite.Legendre

theorem OMA.solution : OMA.R_oeis_a257926_R1.H1 := A257926Finite.Legendre.solution86
