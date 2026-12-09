import MixedPrimes

namespace MixedResidual

set_option maxRecDepth 20000
set_option maxHeartbeats 12000000

theorem forbid_131 : Excluded 131 := 
  composite (F := 269665073) (dvd_pow_add_one_of_powMod 2 (2*131) 269665073 3 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide +kernel)

theorem forbid_139 : Excluded 139 := 
  composite (F := 557) (dvd_pow_add_one_of_powMod 2 (2*139) 557 3 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide +kernel)

theorem forbid_163 : Excluded 163 := 
  composite (F := 653) (dvd_pow_add_one_of_powMod 2 (2*163) 653 3 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide +kernel)

theorem forbid_179 : Excluded 179 := 
  composite (F := 31815461) (dvd_pow_add_one_of_powMod 2 (2*179) 31815461 3 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide +kernel)

theorem forbid_211 : Excluded 211 := 
  composite (F := 95110361) (dvd_pow_add_one_of_powMod 2 (2*211) 95110361 3 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide +kernel)

theorem forbid_227 : Excluded 227 := 
  composite (F := 83132849) (dvd_pow_add_one_of_powMod 2 (2*227) 83132849 3 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide +kernel)

theorem forbid_251 : Excluded 251 := 
  composite (F := 5021) (dvd_pow_add_one_of_powMod 2 (2*251) 5021 3 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide +kernel)

theorem forbid_283 : Excluded 283 := by
  intro n m h only hb om hd
  have m2 := two_mem h hb om
  have m3108270227561166513471139050917630250627849827446163307471742778796333223910258298061 := successor h m2 prime_3108270227561166513471139050917630250627849827446163307471742778796333223910258298061 (by decide) (index_edge hb om hd (dvd_pow_add_one_of_powMod 2 (2*283) 3108270227561166513471139050917630250627849827446163307471742778796333223910258298061 3 (by decide) (by decide) (by decide +kernel)))
  have m37 := successor h m3108270227561166513471139050917630250627849827446163307471742778796333223910258298061 (by norm_num : Nat.Prime 37) (by decide) (ordinary_edge h only m3108270227561166513471139050917630250627849827446163307471742778796333223910258298061 (by decide) (by decide) (by decide : 37 ∣ 3108270227561166513471139050917630250627849827446163307471742778796333223910258298061+1))
  have m19 := successor h m37 (by norm_num : Nat.Prime 19) (by decide) (ordinary_edge h only m37 (by decide) (by decide) (by decide : 19 ∣ 37+1))
  apply no_square only (by norm_num : Nat.Prime 5) (by decide) (by decide)
  exact double_edge h m2 m19 (by decide) (index_edge hb om hd (dvd_pow_add_one_of_powMod 2 (2*283) 5 3 (by decide) (by decide) (by decide +kernel))) (ordinary_edge h only m19 (by decide) (by decide) (by decide : 5 ∣ 19+1))

theorem forbid_307 : Excluded 307 := 
  composite (F := 1229) (dvd_pow_add_one_of_powMod 2 (2*307) 1229 3 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide +kernel)

theorem forbid_331 : Excluded 331 := 
  composite (F := 589181) (dvd_pow_add_one_of_powMod 2 (2*331) 589181 3 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide +kernel)

theorem forbid_347 : Excluded 347 := 
  composite (F := 2777) (dvd_pow_add_one_of_powMod 2 (2*347) 2777 3 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide +kernel)

theorem forbid_379 : Excluded 379 := by
  intro n m h only hb om hd
  have m2 := two_mem h hb om
  have m4549 := successor h m2 prime_4549 (by decide) (index_edge hb om hd (dvd_pow_add_one_of_powMod 2 (2*379) 4549 3 (by decide) (by decide) (by decide +kernel)))
  apply no_square only (by norm_num : Nat.Prime 5) (by decide) (by decide)
  exact (ordinary_edge h only m4549 (by decide) (by decide) (by decide : 25 ∣ 4549+1)).trans (single_dvd h m4549)

theorem forbid_419 : Excluded 419 := 
  composite (F := 53633) (dvd_pow_add_one_of_powMod 2 (2*419) 53633 3 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide +kernel)

theorem forbid_443 : Excluded 443 := by
  intro n m h only hb om hd
  have m2 := two_mem h hb om
  have m773339215189 := successor h m2 prime_773339215189 (by decide) (index_edge hb om hd (dvd_pow_add_one_of_powMod 2 (2*443) 773339215189 3 (by decide) (by decide) (by decide +kernel)))
  apply no_square only (by norm_num : Nat.Prime 5) (by decide) (by decide)
  exact double_edge h m2 m773339215189 (by decide) (index_edge hb om hd (dvd_pow_add_one_of_powMod 2 (2*443) 5 3 (by decide) (by decide) (by decide +kernel))) (ordinary_edge h only m773339215189 (by decide) (by decide) (by decide : 5 ∣ 773339215189+1))

theorem forbid_467 : Excluded 467 := 
  composite (F := 13453337) (dvd_pow_add_one_of_powMod 2 (2*467) 13453337 3 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide +kernel)

theorem forbid_491 : Excluded 491 := 
  composite (F := 3929) (dvd_pow_add_one_of_powMod 2 (2*491) 3929 3 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide +kernel)

theorem forbid_499 : Excluded 499 := 
  composite (F := 1997) (dvd_pow_add_one_of_powMod 2 (2*499) 1997 3 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide +kernel)

theorem forbid_523 : Excluded 523 := 
  composite (F := 8369) (dvd_pow_add_one_of_powMod 2 (2*523) 8369 3 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide +kernel)

theorem forbid_547 : Excluded 547 := 
  composite (F := 67887077) (dvd_pow_add_one_of_powMod 2 (2*547) 67887077 3 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide +kernel)

theorem forbid_563 : Excluded 563 := 
  composite (F := 51797) (dvd_pow_add_one_of_powMod 2 (2*563) 51797 3 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide +kernel)

theorem forbid_571 : Excluded 571 := 
  composite (F := 94600997) (dvd_pow_add_one_of_powMod 2 (2*571) 94600997 3 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide +kernel)

theorem forbid_587 : Excluded 587 := 
  composite (F := 2434616217281) (dvd_pow_add_one_of_powMod 2 (2*587) 2434616217281 3 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide +kernel)

theorem forbid_619 : Excluded 619 := 
  composite (F := 2477) (dvd_pow_add_one_of_powMod 2 (2*619) 2477 3 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide +kernel)

theorem forbid_643 : Excluded 643 := 
  composite (F := 5926025872693688636842717229) (dvd_pow_add_one_of_powMod 2 (2*643) 5926025872693688636842717229 3 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide +kernel)

theorem forbid_659 : Excluded 659 := 
  composite (F := 5273) (dvd_pow_add_one_of_powMod 2 (2*659) 5273 3 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide +kernel)

theorem forbid_683 : Excluded 683 := 
  composite (F := 4247404264818657138999305956174050798533446150193040233) (dvd_pow_add_one_of_powMod 2 (2*683) 4247404264818657138999305956174050798533446150193040233 3 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide +kernel)

theorem forbid_691 : Excluded 691 := 
  composite (F := 11057) (dvd_pow_add_one_of_powMod 2 (2*691) 11057 3 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide +kernel)

theorem forbid_739 : Excluded 739 := 
  composite (F := 2957) (dvd_pow_add_one_of_powMod 2 (2*739) 2957 3 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide +kernel)

theorem forbid_787 : Excluded 787 := 
  composite (F := 14121929) (dvd_pow_add_one_of_powMod 2 (2*787) 14121929 3 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide +kernel)

theorem forbid_811 : Excluded 811 := 
  composite (F := 5336381) (dvd_pow_add_one_of_powMod 2 (2*811) 5336381 3 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide +kernel)

theorem forbid_827 : Excluded 827 := 
  composite (F := 36389) (dvd_pow_add_one_of_powMod 2 (2*827) 36389 3 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide +kernel)

theorem forbid_859 : Excluded 859 := 
  composite (F := 18970157) (dvd_pow_add_one_of_powMod 2 (2*859) 18970157 3 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide +kernel)

theorem forbid_883 : Excluded 883 := 
  composite (F := 3533) (dvd_pow_add_one_of_powMod 2 (2*883) 3533 3 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide +kernel)

theorem forbid_907 : Excluded 907 := 
  composite (F := 267301538121080056247956934369) (dvd_pow_add_one_of_powMod 2 (2*907) 267301538121080056247956934369 3 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide +kernel)

theorem forbid_947 : Excluded 947 := 
  composite (F := 189401) (dvd_pow_add_one_of_powMod 2 (2*947) 189401 3 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide +kernel)

theorem forbid_971 : Excluded 971 := 
  composite (F := 19421) (dvd_pow_add_one_of_powMod 2 (2*971) 19421 3 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide +kernel)

theorem forbid_1019 : Excluded 1019 := 
  composite (F := 223030353552686687144432969) (dvd_pow_add_one_of_powMod 2 (2*1019) 223030353552686687144432969 3 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide +kernel)

theorem forbid_1051 : Excluded 1051 := 
  composite (F := 92489) (dvd_pow_add_one_of_powMod 2 (2*1051) 92489 4 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide +kernel)

theorem forbid_1091 : Excluded 1091 := 
  composite (F := 2070456161) (dvd_pow_add_one_of_powMod 2 (2*1091) 2070456161 4 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide +kernel)

theorem forbid_1123 : Excluded 1123 := 
  composite (F := 4493) (dvd_pow_add_one_of_powMod 2 (2*1123) 4493 4 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide +kernel)

theorem forbid_1163 : Excluded 1163 := 
  composite (F := 37217) (dvd_pow_add_one_of_powMod 2 (2*1163) 37217 4 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide +kernel)

theorem forbid_1171 : Excluded 1171 := by
  intro n m h only hb om hd
  have m2 := two_mem h hb om
  have m13152673 := successor h m2 prime_13152673 (by decide) (index_edge hb om hd (dvd_pow_add_one_of_powMod 2 (2*1171) 13152673 4 (by decide) (by decide) (by decide +kernel)))
  apply no_square only (by norm_num : Nat.Prime 19) (by decide) (by decide)
  exact (ordinary_edge h only m13152673 (by decide) (by decide) (by decide : 361 ∣ 13152673+1)).trans (single_dvd h m13152673)

theorem forbid_1187 : Excluded 1187 := 
  composite (F := 9497) (dvd_pow_add_one_of_powMod 2 (2*1187) 9497 4 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide +kernel)

theorem forbid_1259 : Excluded 1259 := 
  composite (F := 28277141) (dvd_pow_add_one_of_powMod 2 (2*1259) 28277141 4 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide +kernel)

theorem forbid_1283 : Excluded 1283 := by
  intro n m h only hb om hd
  have m2 := two_mem h hb om
  have m5 := successor h m2 (by norm_num : Nat.Prime 5) (by decide) (index_edge hb om hd (dvd_pow_add_one_of_powMod 2 (2*1283) 5 4 (by decide) (by decide) (by decide +kernel)))
  have m35564761 := successor h m2 prime_35564761 (by decide) (index_edge hb om hd (dvd_pow_add_one_of_powMod 2 (2*1283) 35564761 4 (by decide) (by decide) (by decide +kernel)))
  have m773147 := successor h m35564761 prime_773147 (by decide) (ordinary_edge h only m35564761 (by decide) (by decide) (by decide : 773147 ∣ 35564761+1))
  apply no_square only (by norm_num : Nat.Prime 3) (by decide) (by decide)
  exact double_edge h m5 m773147 (by decide) (ordinary_edge h only m5 (by decide) (by decide) (by decide : 3 ∣ 5+1)) (ordinary_edge h only m773147 (by decide) (by decide) (by decide : 3 ∣ 773147+1))

theorem forbid_1291 : Excluded 1291 := 
  composite (F := 5024694586458429351986046167371826130316951956646312584533) (dvd_pow_add_one_of_powMod 2 (2*1291) 5024694586458429351986046167371826130316951956646312584533 4 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide +kernel)

theorem forbid_1307 : Excluded 1307 := 
  composite (F := 684869) (dvd_pow_add_one_of_powMod 2 (2*1307) 684869 4 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide +kernel)

theorem forbid_1427 : Excluded 1427 := 
  composite (F := 713501) (dvd_pow_add_one_of_powMod 2 (2*1427) 713501 4 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide +kernel)

theorem forbid_1451 : Excluded 1451 := 
  composite (F := 133493) (dvd_pow_add_one_of_powMod 2 (2*1451) 133493 4 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide +kernel)

theorem forbid_1459 : Excluded 1459 := 
  composite (F := 30277164043193) (dvd_pow_add_one_of_powMod 2 (2*1459) 30277164043193 4 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide +kernel)

theorem forbid_1483 : Excluded 1483 := by
  intro n m h only hb om hd
  have m2 := two_mem h hb om
  have m26071141 := successor h m2 prime_26071141 (by decide) (index_edge hb om hd (dvd_pow_add_one_of_powMod 2 (2*1483) 26071141 4 (by decide) (by decide) (by decide +kernel)))
  have m13035571 := successor h m26071141 prime_13035571 (by decide) (ordinary_edge h only m26071141 (by decide) (by decide) (by decide : 13035571 ∣ 26071141+1))
  apply no_square only (by norm_num : Nat.Prime 11) (by decide) (by decide)
  exact (ordinary_edge h only m13035571 (by decide) (by decide) (by decide : 121 ∣ 13035571+1)).trans (single_dvd h m13035571)

theorem forbid_1499 : Excluded 1499 := 
  composite (F := 36123396542237915182866917) (dvd_pow_add_one_of_powMod 2 (2*1499) 36123396542237915182866917 4 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide +kernel)

theorem forbid_1523 : Excluded 1523 := 
  composite (F := 108020109149) (dvd_pow_add_one_of_powMod 2 (2*1523) 108020109149 4 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide +kernel)

theorem forbid_1531 : Excluded 1531 := 
  composite (F := 108970457) (dvd_pow_add_one_of_powMod 2 (2*1531) 108970457 4 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide +kernel)

theorem forbid_1571 : Excluded 1571 := 
  composite (F := 691241) (dvd_pow_add_one_of_powMod 2 (2*1571) 691241 4 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide +kernel)

theorem forbid_1579 : Excluded 1579 := 
  composite (F := 6317) (dvd_pow_add_one_of_powMod 2 (2*1579) 6317 4 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide +kernel)

theorem forbid_1619 : Excluded 1619 := 
  composite (F := 12953) (dvd_pow_add_one_of_powMod 2 (2*1619) 12953 4 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide +kernel)

theorem forbid_1627 : Excluded 1627 := 
  composite (F := 45557) (dvd_pow_add_one_of_powMod 2 (2*1627) 45557 4 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide +kernel)

theorem forbid_1667 : Excluded 1667 := 
  composite (F := 38180969) (dvd_pow_add_one_of_powMod 2 (2*1667) 38180969 4 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide +kernel)

theorem forbid_1699 : Excluded 1699 := 
  composite (F := 67961) (dvd_pow_add_one_of_powMod 2 (2*1699) 67961 4 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide +kernel)

theorem forbid_1723 : Excluded 1723 := by
  intro n m h only hb om hd
  have m2 := two_mem h hb om
  have m136992911173 := successor h m2 prime_136992911173 (by decide) (index_edge hb om hd (dvd_pow_add_one_of_powMod 2 (2*1723) 136992911173 4 (by decide) (by decide) (by decide +kernel)))
  have m9785207941 := successor h m136992911173 prime_9785207941 (by decide) (ordinary_edge h only m136992911173 (by decide) (by decide) (by decide : 9785207941 ∣ 136992911173+1))
  have m1759 := successor h m9785207941 prime_1759 (by decide) (ordinary_edge h only m9785207941 (by decide) (by decide) (by decide : 1759 ∣ 9785207941+1))
  apply no_square only (by norm_num : Nat.Prime 5) (by decide) (by decide)
  exact double_edge h m2 m1759 (by decide) (index_edge hb om hd (dvd_pow_add_one_of_powMod 2 (2*1723) 5 4 (by decide) (by decide) (by decide +kernel))) (ordinary_edge h only m1759 (by decide) (by decide) (by decide : 5 ∣ 1759+1))

theorem forbid_1747 : Excluded 1747 := 
  composite (F := 27953) (dvd_pow_add_one_of_powMod 2 (2*1747) 27953 4 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide +kernel)

theorem forbid_1787 : Excluded 1787 := 
  composite (F := 264375929) (dvd_pow_add_one_of_powMod 2 (2*1787) 264375929 4 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide +kernel)

theorem forbid_1811 : Excluded 1811 := 
  composite (F := 14489) (dvd_pow_add_one_of_powMod 2 (2*1811) 14489 4 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide +kernel)

theorem forbid_1867 : Excluded 1867 := by
  intro n m h only hb om hd
  have m2 := two_mem h hb om
  have m44809 := successor h m2 prime_44809 (by decide) (index_edge hb om hd (dvd_pow_add_one_of_powMod 2 (2*1867) 44809 4 (by decide) (by decide) (by decide +kernel)))
  apply no_square only (by norm_num : Nat.Prime 5) (by decide) (by decide)
  exact double_edge h m2 m44809 (by decide) (index_edge hb om hd (dvd_pow_add_one_of_powMod 2 (2*1867) 5 4 (by decide) (by decide) (by decide +kernel))) (ordinary_edge h only m44809 (by decide) (by decide) (by decide : 5 ∣ 44809+1))

theorem forbid_1907 : Excluded 1907 := by
  intro n m h only hb om hd
  have m2 := two_mem h hb om
  have m1807837 := successor h m2 prime_1807837 (by decide) (index_edge hb om hd (dvd_pow_add_one_of_powMod 2 (2*1907) 1807837 4 (by decide) (by decide) (by decide +kernel)))
  have m903919 := successor h m1807837 prime_903919 (by decide) (ordinary_edge h only m1807837 (by decide) (by decide) (by decide : 903919 ∣ 1807837+1))
  apply no_square only (by norm_num : Nat.Prime 5) (by decide) (by decide)
  exact double_edge h m2 m903919 (by decide) (index_edge hb om hd (dvd_pow_add_one_of_powMod 2 (2*1907) 5 4 (by decide) (by decide) (by decide +kernel))) (ordinary_edge h only m903919 (by decide) (by decide) (by decide : 5 ∣ 903919+1))

theorem forbid_1931 : Excluded 1931 := by
  intro n m h only hb om hd
  have m2 := two_mem h hb om
  have m8550469 := successor h m2 prime_8550469 (by decide) (index_edge hb om hd (dvd_pow_add_one_of_powMod 2 (2*1931) 8550469 4 (by decide) (by decide) (by decide +kernel)))
  apply no_square only (by norm_num : Nat.Prime 5) (by decide) (by decide)
  exact double_edge h m2 m8550469 (by decide) (index_edge hb om hd (dvd_pow_add_one_of_powMod 2 (2*1931) 5 4 (by decide) (by decide) (by decide +kernel))) (ordinary_edge h only m8550469 (by decide) (by decide) (by decide : 5 ∣ 8550469+1))

theorem forbid_1979 : Excluded 1979 := by
  intro n m h only hb om hd
  have m2 := two_mem h hb om
  have m252587078442657646537 := successor h m2 prime_252587078442657646537 (by decide) (index_edge hb om hd (dvd_pow_add_one_of_powMod 2 (2*1979) 252587078442657646537 4 (by decide) (by decide) (by decide +kernel)))
  have m29 := successor h m252587078442657646537 (by norm_num : Nat.Prime 29) (by decide) (ordinary_edge h only m252587078442657646537 (by decide) (by decide) (by decide : 29 ∣ 252587078442657646537+1))
  apply no_square only (by norm_num : Nat.Prime 5) (by decide) (by decide)
  exact double_edge h m2 m29 (by decide) (index_edge hb om hd (dvd_pow_add_one_of_powMod 2 (2*1979) 5 4 (by decide) (by decide) (by decide +kernel))) (ordinary_edge h only m29 (by decide) (by decide) (by decide : 5 ∣ 29+1))

theorem forbid_1987 : Excluded 1987 := 
  composite (F := 7949) (dvd_pow_add_one_of_powMod 2 (2*1987) 7949 4 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide +kernel)

theorem forbid_2003 : Excluded 2003 := 
  composite (F := 250739578049) (dvd_pow_add_one_of_powMod 2 (2*2003) 250739578049 4 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide +kernel)

theorem forbid_2011 : Excluded 2011 := by
  intro n m h only hb om hd
  have m2 := two_mem h hb om
  have m24133 := successor h m2 prime_24133 (by decide) (index_edge hb om hd (dvd_pow_add_one_of_powMod 2 (2*2011) 24133 4 (by decide) (by decide) (by decide +kernel)))
  have m1097 := successor h m24133 prime_1097 (by decide) (ordinary_edge h only m24133 (by decide) (by decide) (by decide : 1097 ∣ 24133+1))
  apply no_square only (by norm_num : Nat.Prime 3) (by decide) (by decide)
  exact (ordinary_edge h only m1097 (by decide) (by decide) (by decide : 9 ∣ 1097+1)).trans (single_dvd h m1097)

theorem forbid_2027 : Excluded 2027 := 
  composite (F := 16217) (dvd_pow_add_one_of_powMod 2 (2*2027) 16217 4 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide +kernel)

theorem forbid_2083 : Excluded 2083 := 
  composite (F := 5082521) (dvd_pow_add_one_of_powMod 2 (2*2083) 5082521 4 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide +kernel)

theorem forbid_2099 : Excluded 2099 := 
  composite (F := 92357) (dvd_pow_add_one_of_powMod 2 (2*2099) 92357 4 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide +kernel)

theorem forbid_2131 : Excluded 2131 := 
  composite (F := 33584561) (dvd_pow_add_one_of_powMod 2 (2*2131) 33584561 4 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide +kernel)

theorem forbid_2179 : Excluded 2179 := 
  composite (F := 409199473997) (dvd_pow_add_one_of_powMod 2 (2*2179) 409199473997 4 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide +kernel)

theorem forbid_2203 : Excluded 2203 := by
  intro n m h only hb om hd
  have m2 := two_mem h hb om
  have m26437 := successor h m2 prime_26437 (by decide) (index_edge hb om hd (dvd_pow_add_one_of_powMod 2 (2*2203) 26437 4 (by decide) (by decide) (by decide +kernel)))
  have m13219 := successor h m26437 prime_13219 (by decide) (ordinary_edge h only m26437 (by decide) (by decide) (by decide : 13219 ∣ 26437+1))
  apply no_square only (by norm_num : Nat.Prime 5) (by decide) (by decide)
  exact double_edge h m2 m13219 (by decide) (index_edge hb om hd (dvd_pow_add_one_of_powMod 2 (2*2203) 5 4 (by decide) (by decide) (by decide +kernel))) (ordinary_edge h only m13219 (by decide) (by decide) (by decide : 5 ∣ 13219+1))

theorem forbid_2243 : Excluded 2243 := 
  composite (F := 71777) (dvd_pow_add_one_of_powMod 2 (2*2243) 71777 4 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide +kernel)

theorem forbid_2251 : Excluded 2251 := by
  intro n m h only hb om hd
  have m2 := two_mem h hb om
  have m837373 := successor h m2 prime_837373 (by decide) (index_edge hb om hd (dvd_pow_add_one_of_powMod 2 (2*2251) 837373 4 (by decide) (by decide) (by decide +kernel)))
  have m71 := successor h m837373 (by norm_num : Nat.Prime 71) (by decide) (ordinary_edge h only m837373 (by decide) (by decide) (by decide : 71 ∣ 837373+1))
  apply no_square only (by norm_num : Nat.Prime 3) (by decide) (by decide)
  exact (ordinary_edge h only m71 (by decide) (by decide) (by decide : 9 ∣ 71+1)).trans (single_dvd h m71)

theorem forbid_2267 : Excluded 2267 := by
  intro n m h only hb om hd
  have m2 := two_mem h hb om
  have m434417855820434767471513 := successor h m2 prime_434417855820434767471513 (by decide) (index_edge hb om hd (dvd_pow_add_one_of_powMod 2 (2*2267) 434417855820434767471513 4 (by decide) (by decide) (by decide +kernel)))
  have m2393 := successor h m434417855820434767471513 prime_2393 (by decide) (ordinary_edge h only m434417855820434767471513 (by decide) (by decide) (by decide : 2393 ∣ 434417855820434767471513+1))
  apply no_square only (by norm_num : Nat.Prime 3) (by decide) (by decide)
  exact (ordinary_edge h only m2393 (by decide) (by decide) (by decide : 9 ∣ 2393+1)).trans (single_dvd h m2393)

theorem forbid_2339 : Excluded 2339 := 
  composite (F := 355529) (dvd_pow_add_one_of_powMod 2 (2*2339) 355529 4 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide +kernel)

theorem forbid_2347 : Excluded 2347 := 
  composite (F := 628997) (dvd_pow_add_one_of_powMod 2 (2*2347) 628997 4 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide +kernel)

theorem forbid_2371 : Excluded 2371 := 
  composite (F := 493169) (dvd_pow_add_one_of_powMod 2 (2*2371) 493169 4 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide +kernel)

theorem forbid_2411 : Excluded 2411 := 
  composite (F := 18233804717) (dvd_pow_add_one_of_powMod 2 (2*2411) 18233804717 4 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide +kernel)

theorem forbid_2459 : Excluded 2459 := 
  composite (F := 4150793) (dvd_pow_add_one_of_powMod 2 (2*2459) 4150793 4 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide +kernel)

theorem forbid_2467 : Excluded 2467 := 
  composite (F := 1090384397) (dvd_pow_add_one_of_powMod 2 (2*2467) 1090384397 4 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide +kernel)

theorem forbid_2531 : Excluded 2531 := 
  composite (F := 20249) (dvd_pow_add_one_of_powMod 2 (2*2531) 20249 4 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide +kernel)

theorem forbid_2539 : Excluded 2539 := 
  composite (F := 101561) (dvd_pow_add_one_of_powMod 2 (2*2539) 101561 4 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide +kernel)

theorem forbid_2579 : Excluded 2579 := by
  intro n m h only hb om hd
  have m2 := two_mem h hb om
  have m30949 := successor h m2 prime_30949 (by decide) (index_edge hb om hd (dvd_pow_add_one_of_powMod 2 (2*2579) 30949 4 (by decide) (by decide) (by decide +kernel)))
  apply no_square only (by norm_num : Nat.Prime 5) (by decide) (by decide)
  exact (ordinary_edge h only m30949 (by decide) (by decide) (by decide : 25 ∣ 30949+1)).trans (single_dvd h m30949)

theorem forbid_10000499 : Excluded 10000499 := by
  intro n m h only hb om hd
  have m2 := two_mem h hb om
  have m120005989 := successor h m2 prime_120005989 (by decide) (index_edge hb om hd (dvd_pow_add_one_of_powMod 2 (2*10000499) 120005989 7 (by decide) (by decide) (by decide +kernel)))
  apply no_square only (by norm_num : Nat.Prime 5) (by decide) (by decide)
  exact double_edge h m2 m120005989 (by decide) (index_edge hb om hd (dvd_pow_add_one_of_powMod 2 (2*10000499) 5 7 (by decide) (by decide) (by decide +kernel))) (ordinary_edge h only m120005989 (by decide) (by decide) (by decide : 5 ∣ 120005989+1))

theorem forbid_2683 : Excluded 2683 := 
  composite (F := 10733) (dvd_pow_add_one_of_powMod 2 (2*2683) 10733 4 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide +kernel)

theorem forbid_2699 : Excluded 2699 := 
  composite (F := 25669713977) (dvd_pow_add_one_of_powMod 2 (2*2699) 25669713977 4 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide +kernel)

theorem forbid_2707 : Excluded 2707 := by
  intro n m h only hb om hd
  have m2 := two_mem h hb om
  have m62629153 := successor h m2 prime_62629153 (by decide) (index_edge hb om hd (dvd_pow_add_one_of_powMod 2 (2*2707) 62629153 4 (by decide) (by decide) (by decide +kernel)))
  apply no_square only (by norm_num : Nat.Prime 7) (by decide) (by decide)
  exact (ordinary_edge h only m62629153 (by decide) (by decide) (by decide : 49 ∣ 62629153+1)).trans (single_dvd h m62629153)

theorem forbid_2731 : Excluded 2731 := 
  composite (F := 305873) (dvd_pow_add_one_of_powMod 2 (2*2731) 305873 4 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide +kernel)

theorem forbid_2803 : Excluded 2803 := 
  composite (F := 11213) (dvd_pow_add_one_of_powMod 2 (2*2803) 11213 4 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide +kernel)

theorem forbid_2819 : Excluded 2819 := 
  composite (F := 293177) (dvd_pow_add_one_of_powMod 2 (2*2819) 293177 4 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide +kernel)

theorem forbid_2843 : Excluded 2843 := 
  composite (F := 45021749) (dvd_pow_add_one_of_powMod 2 (2*2843) 45021749 4 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide +kernel)

theorem forbid_2851 : Excluded 2851 := 
  composite (F := 250889) (dvd_pow_add_one_of_powMod 2 (2*2851) 250889 4 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide +kernel)

theorem forbid_2939 : Excluded 2939 := 
  composite (F := 199853) (dvd_pow_add_one_of_powMod 2 (2*2939) 199853 4 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide +kernel)

theorem forbid_2963 : Excluded 2963 := 
  composite (F := 896781581) (dvd_pow_add_one_of_powMod 2 (2*2963) 896781581 4 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide +kernel)

theorem forbid_2971 : Excluded 2971 := 
  composite (F := 125579422939736807686037) (dvd_pow_add_one_of_powMod 2 (2*2971) 125579422939736807686037 4 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide +kernel)

theorem forbid_3011 : Excluded 3011 := 
  composite (F := 7220236266209) (dvd_pow_add_one_of_powMod 2 (2*3011) 7220236266209 4 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide +kernel)

theorem forbid_3019 : Excluded 3019 := 
  composite (F := 3034173155873) (dvd_pow_add_one_of_powMod 2 (2*3019) 3034173155873 4 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide +kernel)

theorem forbid_3067 : Excluded 3067 := 
  composite (F := 12269) (dvd_pow_add_one_of_powMod 2 (2*3067) 12269 4 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide +kernel)

theorem forbid_3083 : Excluded 3083 := by
  intro n m h only hb om hd
  have m2 := two_mem h hb om
  have m4680277611337 := successor h m2 prime_4680277611337 (by decide) (index_edge hb om hd (dvd_pow_add_one_of_powMod 2 (2*3083) 4680277611337 4 (by decide) (by decide) (by decide +kernel)))
  have m334305543667 := successor h m4680277611337 prime_334305543667 (by decide) (ordinary_edge h only m4680277611337 (by decide) (by decide) (by decide : 334305543667 ∣ 4680277611337+1))
  have m37 := successor h m334305543667 (by norm_num : Nat.Prime 37) (by decide) (ordinary_edge h only m334305543667 (by decide) (by decide) (by decide : 37 ∣ 334305543667+1))
  have m19 := successor h m37 (by norm_num : Nat.Prime 19) (by decide) (ordinary_edge h only m37 (by decide) (by decide) (by decide : 19 ∣ 37+1))
  apply no_square only (by norm_num : Nat.Prime 5) (by decide) (by decide)
  exact double_edge h m2 m19 (by decide) (index_edge hb om hd (dvd_pow_add_one_of_powMod 2 (2*3083) 5 4 (by decide) (by decide) (by decide +kernel))) (ordinary_edge h only m19 (by decide) (by decide) (by decide : 5 ∣ 19+1))

theorem forbid_3163 : Excluded 3163 := 
  composite (F := 12653) (dvd_pow_add_one_of_powMod 2 (2*3163) 12653 4 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide +kernel)

theorem forbid_3187 : Excluded 3187 := 
  composite (F := 50993) (dvd_pow_add_one_of_powMod 2 (2*3187) 50993 4 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide +kernel)

theorem forbid_3203 : Excluded 3203 := 
  composite (F := 9557753) (dvd_pow_add_one_of_powMod 2 (2*3203) 9557753 4 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide +kernel)

theorem forbid_3251 : Excluded 3251 := by
  intro n m h only hb om hd
  have m2 := two_mem h hb om
  have m22447243681389111753781 := successor h m2 prime_22447243681389111753781 (by decide) (index_edge hb om hd (dvd_pow_add_one_of_powMod 2 (2*3251) 22447243681389111753781 4 (by decide) (by decide) (by decide +kernel)))
  have m88374975123579180133 := successor h m22447243681389111753781 prime_88374975123579180133 (by decide) (ordinary_edge h only m22447243681389111753781 (by decide) (by decide) (by decide : 88374975123579180133 ∣ 22447243681389111753781+1))
  have m6312498223112798581 := successor h m88374975123579180133 prime_6312498223112798581 (by decide) (ordinary_edge h only m88374975123579180133 (by decide) (by decide) (by decide : 6312498223112798581 ∣ 88374975123579180133+1))
  have m479600229684911 := successor h m6312498223112798581 prime_479600229684911 (by decide) (ordinary_edge h only m6312498223112798581 (by decide) (by decide) (by decide : 479600229684911 ∣ 6312498223112798581+1))
  apply no_square only (by norm_num : Nat.Prime 7) (by decide) (by decide)
  exact (ordinary_edge h only m479600229684911 (by decide) (by decide) (by decide : 49 ∣ 479600229684911+1)).trans (single_dvd h m479600229684911)

theorem forbid_3259 : Excluded 3259 := 
  composite (F := 13037) (dvd_pow_add_one_of_powMod 2 (2*3259) 13037 4 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide +kernel)

theorem forbid_3299 : Excluded 3299 := 
  composite (F := 26393) (dvd_pow_add_one_of_powMod 2 (2*3299) 26393 4 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide +kernel)

theorem forbid_3307 : Excluded 3307 := 
  composite (F := 13229) (dvd_pow_add_one_of_powMod 2 (2*3307) 13229 4 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide +kernel)

theorem forbid_3323 : Excluded 3323 := 
  composite (F := 454651783349) (dvd_pow_add_one_of_powMod 2 (2*3323) 454651783349 4 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide +kernel)

theorem forbid_3331 : Excluded 3331 := 
  composite (F := 1252457) (dvd_pow_add_one_of_powMod 2 (2*3331) 1252457 4 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide +kernel)

theorem forbid_3347 : Excluded 3347 := by
  intro n m h only hb om hd
  have m2 := two_mem h hb om
  have m321313 := successor h m2 prime_321313 (by decide) (index_edge hb om hd (dvd_pow_add_one_of_powMod 2 (2*3347) 321313 4 (by decide) (by decide) (by decide +kernel)))
  have m59 := successor h m321313 (by norm_num : Nat.Prime 59) (by decide) (ordinary_edge h only m321313 (by decide) (by decide) (by decide : 59 ∣ 321313+1))
  apply no_square only (by norm_num : Nat.Prime 5) (by decide) (by decide)
  exact double_edge h m2 m59 (by decide) (index_edge hb om hd (dvd_pow_add_one_of_powMod 2 (2*3347) 5 4 (by decide) (by decide) (by decide +kernel))) (ordinary_edge h only m59 (by decide) (by decide) (by decide : 5 ∣ 59+1))

theorem forbid_3371 : Excluded 3371 := 
  composite (F := 2534993) (dvd_pow_add_one_of_powMod 2 (2*3371) 2534993 4 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide +kernel)

theorem forbid_3467 : Excluded 3467 := 
  composite (F := 27737) (dvd_pow_add_one_of_powMod 2 (2*3467) 27737 4 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide +kernel)

theorem forbid_3491 : Excluded 3491 := 
  composite (F := 69821) (dvd_pow_add_one_of_powMod 2 (2*3491) 69821 4 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide +kernel)

theorem forbid_3499 : Excluded 3499 := 
  composite (F := 13997) (dvd_pow_add_one_of_powMod 2 (2*3499) 13997 4 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide +kernel)

theorem forbid_3539 : Excluded 3539 := 
  composite (F := 2491457) (dvd_pow_add_one_of_powMod 2 (2*3539) 2491457 4 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide +kernel)

theorem forbid_3547 : Excluded 3547 := 
  composite (F := 18955169) (dvd_pow_add_one_of_powMod 2 (2*3547) 18955169 4 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide +kernel)

theorem forbid_3571 : Excluded 3571 := 
  composite (F := 553747829) (dvd_pow_add_one_of_powMod 2 (2*3571) 553747829 4 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide +kernel)

theorem forbid_3643 : Excluded 3643 := by
  intro n m h only hb om hd
  have m2 := two_mem h hb om
  have m43717 := successor h m2 prime_43717 (by decide) (index_edge hb om hd (dvd_pow_add_one_of_powMod 2 (2*3643) 43717 4 (by decide) (by decide) (by decide +kernel)))
  have m21859 := successor h m43717 prime_21859 (by decide) (ordinary_edge h only m43717 (by decide) (by decide) (by decide : 21859 ∣ 43717+1))
  apply no_square only (by norm_num : Nat.Prime 5) (by decide) (by decide)
  exact double_edge h m2 m21859 (by decide) (index_edge hb om hd (dvd_pow_add_one_of_powMod 2 (2*3643) 5 4 (by decide) (by decide) (by decide +kernel))) (ordinary_edge h only m21859 (by decide) (by decide) (by decide : 5 ∣ 21859+1))

theorem forbid_3659 : Excluded 3659 := 
  composite (F := 468353) (dvd_pow_add_one_of_powMod 2 (2*3659) 468353 4 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide +kernel)

theorem forbid_3691 : Excluded 3691 := 
  composite (F := 103349) (dvd_pow_add_one_of_powMod 2 (2*3691) 103349 4 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide +kernel)

theorem forbid_3739 : Excluded 3739 := 
  composite (F := 14957) (dvd_pow_add_one_of_powMod 2 (2*3739) 14957 4 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide +kernel)

theorem forbid_3779 : Excluded 3779 := 
  composite (F := 166502741) (dvd_pow_add_one_of_powMod 2 (2*3779) 166502741 4 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide +kernel)

theorem forbid_3803 : Excluded 3803 := by
  intro n m h only hb om hd
  have m2 := two_mem h hb om
  have m365089 := successor h m2 prime_365089 (by decide) (index_edge hb om hd (dvd_pow_add_one_of_powMod 2 (2*3803) 365089 4 (by decide) (by decide) (by decide +kernel)))
  apply no_square only (by norm_num : Nat.Prime 5) (by decide) (by decide)
  exact double_edge h m2 m365089 (by decide) (index_edge hb om hd (dvd_pow_add_one_of_powMod 2 (2*3803) 5 4 (by decide) (by decide) (by decide +kernel))) (ordinary_edge h only m365089 (by decide) (by decide) (by decide : 5 ∣ 365089+1))

theorem forbid_3851 : Excluded 3851 := 
  composite (F := 30809) (dvd_pow_add_one_of_powMod 2 (2*3851) 30809 4 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide +kernel)

theorem forbid_3907 : Excluded 3907 := 
  composite (F := 15629) (dvd_pow_add_one_of_powMod 2 (2*3907) 15629 4 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide +kernel)

theorem forbid_3923 : Excluded 3923 := 
  composite (F := 4315301) (dvd_pow_add_one_of_powMod 2 (2*3923) 4315301 4 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide +kernel)

theorem forbid_3931 : Excluded 3931 := 
  composite (F := 298757) (dvd_pow_add_one_of_powMod 2 (2*3931) 298757 4 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide +kernel)

theorem forbid_3947 : Excluded 3947 := by
  intro n m h only hb om hd
  have m2 := two_mem h hb om
  have m170368309 := successor h m2 prime_170368309 (by decide) (index_edge hb om hd (dvd_pow_add_one_of_powMod 2 (2*3947) 170368309 4 (by decide) (by decide) (by decide +kernel)))
  apply no_square only (by norm_num : Nat.Prime 5) (by decide) (by decide)
  exact double_edge h m2 m170368309 (by decide) (index_edge hb om hd (dvd_pow_add_one_of_powMod 2 (2*3947) 5 4 (by decide) (by decide) (by decide +kernel))) (ordinary_edge h only m170368309 (by decide) (by decide) (by decide : 5 ∣ 170368309+1))

theorem forbid_4003 : Excluded 4003 := by
  intro n m h only hb om hd
  have m2 := two_mem h hb om
  have m624469 := successor h m2 prime_624469 (by decide) (index_edge hb om hd (dvd_pow_add_one_of_powMod 2 (2*4003) 624469 4 (by decide) (by decide) (by decide +kernel)))
  apply no_square only (by norm_num : Nat.Prime 5) (by decide) (by decide)
  exact double_edge h m2 m624469 (by decide) (index_edge hb om hd (dvd_pow_add_one_of_powMod 2 (2*4003) 5 4 (by decide) (by decide) (by decide +kernel))) (ordinary_edge h only m624469 (by decide) (by decide) (by decide : 5 ∣ 624469+1))

theorem forbid_4019 : Excluded 4019 := by
  intro n m h only hb om hd
  have m2 := two_mem h hb om
  have m1006649106109 := successor h m2 prime_1006649106109 (by decide) (index_edge hb om hd (dvd_pow_add_one_of_powMod 2 (2*4019) 1006649106109 4 (by decide) (by decide) (by decide +kernel)))
  apply no_square only (by norm_num : Nat.Prime 5) (by decide) (by decide)
  exact double_edge h m2 m1006649106109 (by decide) (index_edge hb om hd (dvd_pow_add_one_of_powMod 2 (2*4019) 5 4 (by decide) (by decide) (by decide +kernel))) (ordinary_edge h only m1006649106109 (by decide) (by decide) (by decide : 5 ∣ 1006649106109+1))

theorem forbid_4027 : Excluded 4027 := 
  composite (F := 64433) (dvd_pow_add_one_of_powMod 2 (2*4027) 64433 4 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide +kernel)

theorem forbid_4051 : Excluded 4051 := 
  composite (F := 11634473) (dvd_pow_add_one_of_powMod 2 (2*4051) 11634473 4 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide +kernel)

theorem forbid_4091 : Excluded 4091 := by
  intro n m h only hb om hd
  have m2 := two_mem h hb om
  have m32842549 := successor h m2 prime_32842549 (by decide) (index_edge hb om hd (dvd_pow_add_one_of_powMod 2 (2*4091) 32842549 4 (by decide) (by decide) (by decide +kernel)))
  apply no_square only (by norm_num : Nat.Prime 5) (by decide) (by decide)
  exact (ordinary_edge h only m32842549 (by decide) (by decide) (by decide : 25 ∣ 32842549+1)).trans (single_dvd h m32842549)

theorem square_2659 : Excluded (2659^2) :=
  composite (F := 1640305193) (dvd_pow_add_one_of_powMod 2 (2*7070281) 1640305193 7 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide +kernel)

end MixedResidual
