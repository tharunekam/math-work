import W854Original19

/-! W854 uses the original accepted sieve boundaries from stock run 47722870712.
The segmented sieve and popcount are due to @tushargupta-hy. -/

namespace W854.BasinRanks

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def offsets0_30 : List (ℕ × ℕ) := [(167283,1033078),(167291,1033080)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def checked0_30 : PLift (W854.SingleRank18.Checked 7864320 1012932 offsets0_30) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q16063207 : Nat.primeCounting' 16063207 = 1034879 :=
  W854.SingleRank18.point 167283 1033078 W854.SingleRank18.boundary30 checked0_30.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q16063223 : Nat.primeCounting' 16063223 = 1034881 :=
  W854.SingleRank18.point 167291 1033080 W854.SingleRank18.boundary30 checked0_30.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def offsets0_32 : List (ℕ × ℕ) := [(33515,1080123),(33523,1080125),(248078,1105865),(248087,1105866)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def checked0_32 : PLift (W854.SingleRank18.Checked 8388608 1076070 offsets0_32) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q16844247 : Nat.primeCounting' 16844247 = 1081924 :=
  W854.SingleRank18.point 33515 1080123 W854.SingleRank18.boundary32 checked0_32.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q16844263 : Nat.primeCounting' 16844263 = 1081926 :=
  W854.SingleRank18.point 33523 1080125 W854.SingleRank18.boundary32 checked0_32.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q17273373 : Nat.primeCounting' 17273373 = 1107666 :=
  W854.SingleRank18.point 248078 1105865 W854.SingleRank18.boundary32 checked0_32.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q17273390 : Nat.primeCounting' 17273390 = 1107667 :=
  W854.SingleRank18.point 248087 1105866 W854.SingleRank18.boundary32 checked0_32.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def offsets0_33 : List (ℕ × ℕ) := [(142137,1124765),(142147,1124766),(147723,1125426),(147731,1125428)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def checked0_33 : PLift (W854.SingleRank18.Checked 8650752 1107575 offsets0_33) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q17585779 : Nat.primeCounting' 17585779 = 1126566 :=
  W854.SingleRank18.point 142137 1124765 W854.SingleRank18.boundary33 checked0_33.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q17585798 : Nat.primeCounting' 17585798 = 1126567 :=
  W854.SingleRank18.point 142147 1124766 W854.SingleRank18.boundary33 checked0_33.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q17596951 : Nat.primeCounting' 17596951 = 1127227 :=
  W854.SingleRank18.point 147723 1125426 W854.SingleRank18.boundary33 checked0_33.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q17596967 : Nat.primeCounting' 17596967 = 1127229 :=
  W854.SingleRank18.point 147731 1125428 W854.SingleRank18.boundary33 checked0_33.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def offsets0_34 : List (ℕ × ℕ) := [(248011,1168788),(248019,1168790)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def checked0_34 : PLift (W854.SingleRank18.Checked 8912896 1139078 offsets0_34) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q18321815 : Nat.primeCounting' 18321815 = 1170589 :=
  W854.SingleRank18.point 248011 1168788 W854.SingleRank18.boundary34 checked0_34.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q18321831 : Nat.primeCounting' 18321831 = 1170591 :=
  W854.SingleRank18.point 248019 1168790 W854.SingleRank18.boundary34 checked0_34.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def offsets0_35 : List (ℕ × ℕ) := [(57622,1177336),(57631,1177338)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def checked0_35 : PLift (W854.SingleRank18.Checked 9175040 1170466 offsets0_35) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q18465325 : Nat.primeCounting' 18465325 = 1179137 :=
  W854.SingleRank18.point 57622 1177336 W854.SingleRank18.boundary35 checked0_35.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q18465343 : Nat.primeCounting' 18465343 = 1179139 :=
  W854.SingleRank18.point 57631 1177338 W854.SingleRank18.boundary35 checked0_35.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def offsets0_36 : List (ℕ × ℕ) := [(70611,1210161),(70619,1210163)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def checked0_36 : PLift (W854.SingleRank18.Checked 9437184 1201768 offsets0_36) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q19015591 : Nat.primeCounting' 19015591 = 1211962 :=
  W854.SingleRank18.point 70611 1210161 W854.SingleRank18.boundary36 checked0_36.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q19015607 : Nat.primeCounting' 19015607 = 1211964 :=
  W854.SingleRank18.point 70619 1210163 W854.SingleRank18.boundary36 checked0_36.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def offsets0_37 : List (ℕ × ℕ) := [(139451,1249535),(139459,1249537)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def checked0_37 : PLift (W854.SingleRank18.Checked 9699328 1232997 offsets0_37) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q19677559 : Nat.primeCounting' 19677559 = 1251336 :=
  W854.SingleRank18.point 139451 1249535 W854.SingleRank18.boundary37 checked0_37.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q19677575 : Nat.primeCounting' 19677575 = 1251338 :=
  W854.SingleRank18.point 139459 1249537 W854.SingleRank18.boundary37 checked0_37.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def offsets0_38 : List (ℕ × ℕ) := [(192307,1287063),(192315,1287064),(257855,1294809),(257863,1294811)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def checked0_38 : PLift (W854.SingleRank18.Checked 9961472 1264210 offsets0_38) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q20307559 : Nat.primeCounting' 20307559 = 1288864 :=
  W854.SingleRank18.point 192307 1287063 W854.SingleRank18.boundary38 checked0_38.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q20307575 : Nat.primeCounting' 20307575 = 1288865 :=
  W854.SingleRank18.point 192315 1287064 W854.SingleRank18.boundary38 checked0_38.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q20438654 : Nat.primeCounting' 20438654 = 1296610 :=
  W854.SingleRank18.point 257855 1294809 W854.SingleRank18.boundary38 checked0_38.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q20438671 : Nat.primeCounting' 20438671 = 1296612 :=
  W854.SingleRank18.point 257863 1294811 W854.SingleRank18.boundary38 checked0_38.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def offsets0_39 : List (ℕ × ℕ) := [(230379,1322708),(230387,1322709)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def checked0_39 : PLift (W854.SingleRank18.Checked 10223616 1295305 offsets0_39) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q20907991 : Nat.primeCounting' 20907991 = 1324509 :=
  W854.SingleRank18.point 230379 1322708 W854.SingleRank18.boundary39 checked0_39.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q20908007 : Nat.primeCounting' 20908007 = 1324510 :=
  W854.SingleRank18.point 230387 1322709 W854.SingleRank18.boundary39 checked0_39.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def offsets0_40 : List (ℕ × ℕ) := [(253395,1356539),(253403,1356540)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def checked0_40 : PLift (W854.SingleRank18.Checked 10485760 1326429 offsets0_40) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q21478311 : Nat.primeCounting' 21478311 = 1358340 :=
  W854.SingleRank18.point 253395 1356539 W854.SingleRank18.boundary40 checked0_40.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q21478327 : Nat.primeCounting' 21478327 = 1358341 :=
  W854.SingleRank18.point 253403 1356540 W854.SingleRank18.boundary40 checked0_40.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def offsets0_41 : List (ℕ × ℕ) := [(261899,1388611),(261907,1388613)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def checked0_41 : PLift (W854.SingleRank18.Checked 10747904 1357581 offsets0_41) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q22019607 : Nat.primeCounting' 22019607 = 1390412 :=
  W854.SingleRank18.point 261899 1388611 W854.SingleRank18.boundary41 checked0_41.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q22019623 : Nat.primeCounting' 22019623 = 1390414 :=
  W854.SingleRank18.point 261907 1388613 W854.SingleRank18.boundary41 checked0_41.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def offsets0_42 : List (ℕ × ℕ) := [(256331,1418787),(256339,1418790)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def checked0_42 : PLift (W854.SingleRank18.Checked 11010048 1388638 offsets0_42) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q22532759 : Nat.primeCounting' 22532759 = 1420588 :=
  W854.SingleRank18.point 256331 1418787 W854.SingleRank18.boundary42 checked0_42.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q22532775 : Nat.primeCounting' 22532775 = 1420591 :=
  W854.SingleRank18.point 256339 1418790 W854.SingleRank18.boundary42 checked0_42.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def offsets0_43 : List (ℕ × ℕ) := [(235611,1447371),(235619,1447372)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def checked0_43 : PLift (W854.SingleRank18.Checked 11272192 1419483 offsets0_43) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q23015607 : Nat.primeCounting' 23015607 = 1449172 :=
  W854.SingleRank18.point 235611 1447371 W854.SingleRank18.boundary43 checked0_43.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q23015623 : Nat.primeCounting' 23015623 = 1449173 :=
  W854.SingleRank18.point 235619 1447372 W854.SingleRank18.boundary43 checked0_43.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def offsets0_44 : List (ℕ × ℕ) := [(202123,1474336),(202131,1474337)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def checked0_44 : PLift (W854.SingleRank18.Checked 11534336 1450512 offsets0_44) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q23472919 : Nat.primeCounting' 23472919 = 1476137 :=
  W854.SingleRank18.point 202123 1474336 W854.SingleRank18.boundary44 checked0_44.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q23472935 : Nat.primeCounting' 23472935 = 1476138 :=
  W854.SingleRank18.point 202131 1474337 W854.SingleRank18.boundary44 checked0_44.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def offsets0_45 : List (ℕ × ℕ) := [(28871,1484774),(28879,1484777),(155699,1499678),(155707,1499679)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def checked0_45 : PLift (W854.SingleRank18.Checked 11796480 1481372 offsets0_45) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q23650702 : Nat.primeCounting' 23650702 = 1486575 :=
  W854.SingleRank18.point 28871 1484774 W854.SingleRank18.boundary45 checked0_45.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q23650719 : Nat.primeCounting' 23650719 = 1486578 :=
  W854.SingleRank18.point 28879 1484777 W854.SingleRank18.boundary45 checked0_45.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q23904359 : Nat.primeCounting' 23904359 = 1501479 :=
  W854.SingleRank18.point 155699 1499678 W854.SingleRank18.boundary45 checked0_45.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q23904375 : Nat.primeCounting' 23904375 = 1501480 :=
  W854.SingleRank18.point 155707 1499679 W854.SingleRank18.boundary45 checked0_45.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def offsets0_46 : List (ℕ × ℕ) := [(18866,1514435),(18875,1514436),(96291,1523619),(96299,1523621)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def checked0_46 : PLift (W854.SingleRank18.Checked 12058624 1512221 offsets0_46) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q24154981 : Nat.primeCounting' 24154981 = 1516236 :=
  W854.SingleRank18.point 18866 1514435 W854.SingleRank18.boundary46 checked0_46.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q24154999 : Nat.primeCounting' 24154999 = 1516237 :=
  W854.SingleRank18.point 18875 1514436 W854.SingleRank18.boundary46 checked0_46.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q24309831 : Nat.primeCounting' 24309831 = 1525420 :=
  W854.SingleRank18.point 96291 1523619 W854.SingleRank18.boundary46 checked0_46.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q24309847 : Nat.primeCounting' 24309847 = 1525422 :=
  W854.SingleRank18.point 96299 1523621 W854.SingleRank18.boundary46 checked0_46.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def offsets0_47 : List (ℕ × ℕ) := [(25675,1546145),(25683,1546147),(205883,1567240),(205891,1567243)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def checked0_47 : PLift (W854.SingleRank18.Checked 12320768 1543077 offsets0_47) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q24692887 : Nat.primeCounting' 24692887 = 1547946 :=
  W854.SingleRank18.point 25675 1546145 W854.SingleRank18.boundary47 checked0_47.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q24692903 : Nat.primeCounting' 24692903 = 1547948 :=
  W854.SingleRank18.point 25683 1546147 W854.SingleRank18.boundary47 checked0_47.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q25053303 : Nat.primeCounting' 25053303 = 1569041 :=
  W854.SingleRank18.point 205883 1567240 W854.SingleRank18.boundary47 checked0_47.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q25053319 : Nat.primeCounting' 25053319 = 1569044 :=
  W854.SingleRank18.point 205891 1567243 W854.SingleRank18.boundary47 checked0_47.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def offsets0_48 : List (ℕ × ℕ) := [(112499,1586970),(112507,1586971),(245796,1602610),(245805,1602612)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def checked0_48 : PLift (W854.SingleRank18.Checked 12582912 1573860 offsets0_48) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q25390823 : Nat.primeCounting' 25390823 = 1588771 :=
  W854.SingleRank18.point 112499 1586970 W854.SingleRank18.boundary48 checked0_48.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q25390839 : Nat.primeCounting' 25390839 = 1588772 :=
  W854.SingleRank18.point 112507 1586971 W854.SingleRank18.boundary48 checked0_48.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q25657416 : Nat.primeCounting' 25657416 = 1604411 :=
  W854.SingleRank18.point 245796 1602610 W854.SingleRank18.boundary48 checked0_48.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q25657435 : Nat.primeCounting' 25657435 = 1604413 :=
  W854.SingleRank18.point 245805 1602612 W854.SingleRank18.boundary48 checked0_48.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def offsets0_49 : List (ℕ × ℕ) := [(8195,1605467),(8203,1605469),(156179,1622878),(156187,1622880)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def checked0_49 : PLift (W854.SingleRank18.Checked 12845056 1604509 offsets0_49) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q25706503 : Nat.primeCounting' 25706503 = 1607268 :=
  W854.SingleRank18.point 8195 1605467 W854.SingleRank18.boundary49 checked0_49.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q25706519 : Nat.primeCounting' 25706519 = 1607270 :=
  W854.SingleRank18.point 8203 1605469 W854.SingleRank18.boundary49 checked0_49.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q26002471 : Nat.primeCounting' 26002471 = 1624679 :=
  W854.SingleRank18.point 156179 1622878 W854.SingleRank18.boundary49 checked0_49.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q26002487 : Nat.primeCounting' 26002487 = 1624681 :=
  W854.SingleRank18.point 156187 1622880 W854.SingleRank18.boundary49 checked0_49.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def offsets0_50 : List (ℕ × ℕ) := [(33315,1639123),(33323,1639126),(163283,1654417),(163291,1654419)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def checked0_50 : PLift (W854.SingleRank18.Checked 13107200 1635253 offsets0_50) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q26281031 : Nat.primeCounting' 26281031 = 1640924 :=
  W854.SingleRank18.point 33315 1639123 W854.SingleRank18.boundary50 checked0_50.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q26281047 : Nat.primeCounting' 26281047 = 1640927 :=
  W854.SingleRank18.point 33323 1639126 W854.SingleRank18.boundary50 checked0_50.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q26540967 : Nat.primeCounting' 26540967 = 1656218 :=
  W854.SingleRank18.point 163283 1654417 W854.SingleRank18.boundary50 checked0_50.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q26540983 : Nat.primeCounting' 26540983 = 1656220 :=
  W854.SingleRank18.point 163291 1654419 W854.SingleRank18.boundary50 checked0_50.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def offsets0_51 : List (ℕ × ℕ) := [(23483,1668681),(23491,1668683),(70726,1674218),(70735,1674221),(137603,1682072),(137611,1682074),(244723,1694606),(244731,1694607)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def checked0_51 : PLift (W854.SingleRank18.Checked 13369344 1665975 offsets0_51) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q26785655 : Nat.primeCounting' 26785655 = 1670482 :=
  W854.SingleRank18.point 23483 1668681 W854.SingleRank18.boundary51 checked0_51.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q26785671 : Nat.primeCounting' 26785671 = 1670484 :=
  W854.SingleRank18.point 23491 1668683 W854.SingleRank18.boundary51 checked0_51.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q26880141 : Nat.primeCounting' 26880141 = 1676019 :=
  W854.SingleRank18.point 70726 1674218 W854.SingleRank18.boundary51 checked0_51.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q26880158 : Nat.primeCounting' 26880158 = 1676022 :=
  W854.SingleRank18.point 70735 1674221 W854.SingleRank18.boundary51 checked0_51.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q27013895 : Nat.primeCounting' 27013895 = 1683873 :=
  W854.SingleRank18.point 137603 1682072 W854.SingleRank18.boundary51 checked0_51.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q27013911 : Nat.primeCounting' 27013911 = 1683875 :=
  W854.SingleRank18.point 137611 1682074 W854.SingleRank18.boundary51 checked0_51.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q27228135 : Nat.primeCounting' 27228135 = 1696407 :=
  W854.SingleRank18.point 244723 1694606 W854.SingleRank18.boundary51 checked0_51.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q27228151 : Nat.primeCounting' 27228151 = 1696408 :=
  W854.SingleRank18.point 244731 1694607 W854.SingleRank18.boundary51 checked0_51.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def offsets0_52 : List (ℕ × ℕ) := [(82851,1706266),(82859,1706267),(176131,1717205),(176139,1717206)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def checked0_52 : PLift (W854.SingleRank18.Checked 13631488 1696615 offsets0_52) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q27428679 : Nat.primeCounting' 27428679 = 1708067 :=
  W854.SingleRank18.point 82851 1706266 W854.SingleRank18.boundary52 checked0_52.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q27428695 : Nat.primeCounting' 27428695 = 1708068 :=
  W854.SingleRank18.point 82859 1706267 W854.SingleRank18.boundary52 checked0_52.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q27615239 : Nat.primeCounting' 27615239 = 1719006 :=
  W854.SingleRank18.point 176131 1717205 W854.SingleRank18.boundary52 checked0_52.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q27615255 : Nat.primeCounting' 27615255 = 1719007 :=
  W854.SingleRank18.point 176139 1717206 W854.SingleRank18.boundary52 checked0_52.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def offsets0_53 : List (ℕ × ℕ) := [(1499,1727401),(1507,1727403),(83067,1736918),(83075,1736921),(159219,1745808),(159227,1745810),(230323,1754101),(230331,1754102)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def checked0_53 : PLift (W854.SingleRank18.Checked 13893632 1727239 offsets0_53) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q27790263 : Nat.primeCounting' 27790263 = 1729202 :=
  W854.SingleRank18.point 1499 1727401 W854.SingleRank18.boundary53 checked0_53.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q27790279 : Nat.primeCounting' 27790279 = 1729204 :=
  W854.SingleRank18.point 1507 1727403 W854.SingleRank18.boundary53 checked0_53.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q27953399 : Nat.primeCounting' 27953399 = 1738719 :=
  W854.SingleRank18.point 83067 1736918 W854.SingleRank18.boundary53 checked0_53.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q27953415 : Nat.primeCounting' 27953415 = 1738722 :=
  W854.SingleRank18.point 83075 1736921 W854.SingleRank18.boundary53 checked0_53.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q28105703 : Nat.primeCounting' 28105703 = 1747609 :=
  W854.SingleRank18.point 159219 1745808 W854.SingleRank18.boundary53 checked0_53.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q28105719 : Nat.primeCounting' 28105719 = 1747611 :=
  W854.SingleRank18.point 159227 1745810 W854.SingleRank18.boundary53 checked0_53.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q28247911 : Nat.primeCounting' 28247911 = 1755902 :=
  W854.SingleRank18.point 230323 1754101 W854.SingleRank18.boundary53 checked0_53.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q28247927 : Nat.primeCounting' 28247927 = 1755903 :=
  W854.SingleRank18.point 230331 1754102 W854.SingleRank18.boundary53 checked0_53.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def offsets0_54 : List (ℕ × ℕ) := [(34523,1761836),(34531,1761838),(96411,1769069),(96419,1769071),(154275,1775794),(154283,1775797),(208083,1782051),(208091,1782053),(258131,1787844),(258139,1787846)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def checked0_54 : PLift (W854.SingleRank18.Checked 14155776 1757850 offsets0_54) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q28380599 : Nat.primeCounting' 28380599 = 1763637 :=
  W854.SingleRank18.point 34523 1761836 W854.SingleRank18.boundary54 checked0_54.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q28380615 : Nat.primeCounting' 28380615 = 1763639 :=
  W854.SingleRank18.point 34531 1761838 W854.SingleRank18.boundary54 checked0_54.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q28504375 : Nat.primeCounting' 28504375 = 1770870 :=
  W854.SingleRank18.point 96411 1769069 W854.SingleRank18.boundary54 checked0_54.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q28504391 : Nat.primeCounting' 28504391 = 1770872 :=
  W854.SingleRank18.point 96419 1769071 W854.SingleRank18.boundary54 checked0_54.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q28620103 : Nat.primeCounting' 28620103 = 1777595 :=
  W854.SingleRank18.point 154275 1775794 W854.SingleRank18.boundary54 checked0_54.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q28620119 : Nat.primeCounting' 28620119 = 1777598 :=
  W854.SingleRank18.point 154283 1775797 W854.SingleRank18.boundary54 checked0_54.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q28727719 : Nat.primeCounting' 28727719 = 1783852 :=
  W854.SingleRank18.point 208083 1782051 W854.SingleRank18.boundary54 checked0_54.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q28727735 : Nat.primeCounting' 28727735 = 1783854 :=
  W854.SingleRank18.point 208091 1782053 W854.SingleRank18.boundary54 checked0_54.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q28827815 : Nat.primeCounting' 28827815 = 1789645 :=
  W854.SingleRank18.point 258131 1787844 W854.SingleRank18.boundary54 checked0_54.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q28827831 : Nat.primeCounting' 28827831 = 1789647 :=
  W854.SingleRank18.point 258139 1787846 W854.SingleRank18.boundary54 checked0_54.down

end W854.BasinRanks

#print axioms W854.BasinRanks.q28827831
