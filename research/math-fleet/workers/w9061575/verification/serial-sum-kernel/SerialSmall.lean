import FoldNormal
import CommonPrimeTest

namespace A257926Finite.Legendre.SerialRoots

open OMA.S_oeis_a257926 ShortPi CommonPrimeTest
open FoldRank (Packet ranked tested)
open FoldNormal (extend)

private theorem at_small (rank p : ℕ) (h : p < 200000 ∧ 0 < rank ∧
    primePrefix p = rank-1 ∧ primePrefix (p+1) = rank) : prime rank = p := by
  obtain ⟨hb, hr, h0, h1⟩ := h
  have c0 := (primePrefix_correct (n:=p) (by omega)).trans h0
  have c1 := (primePrefix_correct (n:=p+1) (by omega)).trans h1
  have hp : p.Prime := (Nat.count_succ_eq_succ_count_iff (p:=Nat.Prime) (n:=p)).mp (by omega)
  exact prime_at_of_count hp c0

theorem ranked_211 : prime 47 = 211 := at_small 47 211 (by decide +kernel)

theorem ranked_227 : prime 49 = 227 := at_small 49 227 (by decide +kernel)

theorem ranked_229 : prime 50 = 229 := at_small 50 229 (by decide +kernel)

theorem ranked_271 : prime 58 = 271 := at_small 58 271 (by decide +kernel)

theorem ranked_281 : prime 60 = 281 := at_small 60 281 (by decide +kernel)

theorem ranked_311 : prime 64 = 311 := at_small 64 311 (by decide +kernel)

theorem ranked_331 : prime 67 = 331 := at_small 67 331 (by decide +kernel)

theorem ranked_337 : prime 68 = 337 := at_small 68 337 (by decide +kernel)

theorem ranked_353 : prime 71 = 353 := at_small 71 353 (by decide +kernel)

theorem ranked_401 : prime 79 = 401 := at_small 79 401 (by decide +kernel)

theorem ranked_409 : prime 80 = 409 := at_small 80 409 (by decide +kernel)

theorem ranked_419 : prime 81 = 419 := at_small 81 419 (by decide +kernel)

theorem ranked_421 : prime 82 = 421 := at_small 82 421 (by decide +kernel)

theorem ranked_433 : prime 84 = 433 := at_small 84 433 (by decide +kernel)

theorem ranked_569 : prime 104 = 569 := at_small 104 569 (by decide +kernel)

theorem ranked_593 : prime 108 = 593 := at_small 108 593 (by decide +kernel)

theorem ranked_613 : prime 112 = 613 := at_small 112 613 (by decide +kernel)

theorem ranked_743 : prime 132 = 743 := at_small 132 743 (by decide +kernel)

theorem ranked_827 : prime 144 = 827 := at_small 144 827 (by decide +kernel)

theorem ranked_881 : prime 152 = 881 := at_small 152 881 (by decide +kernel)

theorem ranked_911 : prime 156 = 911 := at_small 156 911 (by decide +kernel)

theorem ranked_977 : prime 165 = 977 := at_small 165 977 (by decide +kernel)

theorem ranked_1019 : prime 171 = 1019 := at_small 171 1019 (by decide +kernel)

theorem ranked_1367 : prime 219 = 1367 := at_small 219 1367 (by decide +kernel)

theorem ranked_1453 : prime 231 = 1453 := at_small 231 1453 (by decide +kernel)

theorem ranked_1579 : prime 249 = 1579 := at_small 249 1579 (by decide +kernel)

theorem ranked_1613 : prime 255 = 1613 := at_small 255 1613 (by decide +kernel)

theorem ranked_1627 : prime 258 = 1627 := at_small 258 1627 (by decide +kernel)

theorem ranked_1657 : prime 260 = 1657 := at_small 260 1657 (by decide +kernel)

theorem ranked_1783 : prime 276 = 1783 := at_small 276 1783 (by decide +kernel)

theorem ranked_1811 : prime 280 = 1811 := at_small 280 1811 (by decide +kernel)

theorem ranked_2011 : prime 305 = 2011 := at_small 305 2011 (by decide +kernel)

theorem ranked_2087 : prime 315 = 2087 := at_small 315 2087 (by decide +kernel)

theorem ranked_2137 : prime 322 = 2137 := at_small 322 2137 (by decide +kernel)

theorem ranked_2383 : prime 354 = 2383 := at_small 354 2383 (by decide +kernel)

theorem ranked_3181 : prime 450 = 3181 := at_small 450 3181 (by decide +kernel)

theorem ranked_3571 : prime 500 = 3571 := at_small 500 3571 (by decide +kernel)

theorem ranked_3697 : prime 516 = 3697 := at_small 516 3697 (by decide +kernel)

theorem ranked_4073 : prime 561 = 4073 := at_small 561 4073 (by decide +kernel)

theorem ranked_4337 : prime 592 = 4337 := at_small 592 4337 (by decide +kernel)

theorem ranked_4657 : prime 630 = 4657 := at_small 630 4657 (by decide +kernel)

theorem ranked_5101 : prime 682 = 5101 := at_small 682 5101 (by decide +kernel)

theorem ranked_5171 : prime 689 = 5171 := at_small 689 5171 (by decide +kernel)

theorem ranked_5939 : prime 780 = 5939 := at_small 780 5939 (by decide +kernel)

theorem ranked_6359 : prime 828 = 6359 := at_small 828 6359 (by decide +kernel)

theorem ranked_6619 : prime 855 = 6619 := at_small 855 6619 (by decide +kernel)

theorem ranked_6701 : prime 864 = 6701 := at_small 864 6701 (by decide +kernel)

theorem ranked_6857 : prime 882 = 6857 := at_small 882 6857 (by decide +kernel)

theorem ranked_8521 : prime 1062 = 8521 := at_small 1062 8521 (by decide +kernel)

theorem ranked_8971 : prime 1116 = 8971 := at_small 1116 8971 (by decide +kernel)

theorem ranked_9871 : prime 1218 = 9871 := at_small 1218 9871 (by decide +kernel)

theorem ranked_11717 : prime 1406 = 11717 := at_small 1406 11717 (by decide +kernel)

theorem ranked_15607 : prime 1820 = 15607 := at_small 1820 15607 (by decide +kernel)

theorem ranked_17669 : prime 2030 = 17669 := at_small 2030 17669 (by decide +kernel)

theorem ranked_17783 : prime 2040 = 17783 := at_small 2040 17783 (by decide +kernel)

theorem ranked_18133 : prime 2079 = 18133 := at_small 2079 18133 (by decide +kernel)

theorem ranked_19661 : prime 2226 = 19661 := at_small 2226 19661 (by decide +kernel)

theorem ranked_20747 : prime 2336 = 20747 := at_small 2336 20747 (by decide +kernel)

theorem ranked_23567 : prime 2622 = 23567 := at_small 2622 23567 (by decide +kernel)

theorem ranked_30047 : prime 3249 = 30047 := at_small 3249 30047 (by decide +kernel)

theorem ranked_30469 : prime 3290 = 30469 := at_small 3290 30469 (by decide +kernel)

theorem ranked_33377 : prime 3575 = 33377 := at_small 3575 33377 (by decide +kernel)

theorem ranked_37397 : prime 3960 = 37397 := at_small 3960 37397 (by decide +kernel)

theorem ranked_39113 : prime 4118 = 39113 := at_small 4118 39113 (by decide +kernel)

theorem ranked_41849 : prime 4374 = 41849 := at_small 4374 41849 (by decide +kernel)

theorem ranked_45887 : prime 4753 = 45887 := at_small 4753 45887 (by decide +kernel)

theorem ranked_69493 : prime 6900 = 69493 := at_small 6900 69493 (by decide +kernel)

theorem ranked_74611 : prime 7360 = 74611 := at_small 7360 74611 (by decide +kernel)

theorem ranked_75611 : prime 7448 = 75611 := at_small 7448 75611 (by decide +kernel)

theorem ranked_76243 : prime 7503 = 76243 := at_small 7503 76243 (by decide +kernel)

theorem ranked_85601 : prime 8330 = 85601 := at_small 8330 85601 (by decide +kernel)

theorem ranked_92243 : prime 8910 = 92243 := at_small 8910 92243 (by decide +kernel)

theorem ranked_94613 : prime 9126 = 94613 := at_small 9126 94613 (by decide +kernel)

theorem ranked_125683 : prime 11792 = 125683 := at_small 11792 125683 (by decide +kernel)

theorem ranked_126011 : prime 11820 = 126011 := at_small 11820 126011 (by decide +kernel)

theorem ranked_144271 : prime 13363 = 144271 := at_small 13363 144271 (by decide +kernel)

theorem ranked_151153 : prime 13944 = 151153 := at_small 13944 151153 (by decide +kernel)

theorem ranked_175937 : prime 15984 = 175937 := at_small 15984 175937 (by decide +kernel)

end A257926Finite.Legendre.SerialRoots
