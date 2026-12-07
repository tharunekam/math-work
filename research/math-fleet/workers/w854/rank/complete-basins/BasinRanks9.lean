import W854Original19

/-! W854 uses the original accepted sieve boundaries from stock run 47722870712.
The segmented sieve and popcount are due to @tushargupta-hy. -/

namespace W854.BasinRanks

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def offsets1_419 : List (ℕ × ℕ) := [(235518,24260371),(235528,24260372)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def checked1_419 : PLift (W854.LastRank19.Checked 228851712 24236814 offsets1_419) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q458174461 : Nat.primeCounting' 458174461 = 24263070 :=
  W854.LastRank19.point 235518 24260371 W854.LastRank19.boundary419 checked1_419.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q458174480 : Nat.primeCounting' 458174480 = 24263071 :=
  W854.LastRank19.point 235528 24260372 W854.LastRank19.boundary419 checked1_419.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def offsets1_433 : List (ℕ × ℕ) := [(103768,24615167),(103777,24615169)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def checked1_433 : PLift (W854.LastRank19.Checked 232521728 24604715 offsets1_433) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q465250992 : Nat.primeCounting' 465250992 = 24617866 :=
  W854.LastRank19.point 103768 24615167 W854.LastRank19.boundary433 checked1_433.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q465251011 : Nat.primeCounting' 465251011 = 24617868 :=
  W854.LastRank19.point 103777 24615169 W854.LastRank19.boundary433 checked1_433.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def offsets1_446 : List (ℕ × ℕ) := [(66458,24952934),(66467,24952935)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def checked1_446 : PLift (W854.LastRank19.Checked 235929600 24946207 offsets1_446) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q471992116 : Nat.primeCounting' 471992116 = 24955633 :=
  W854.LastRank19.point 66458 24952934 W854.LastRank19.boundary446 checked1_446.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q471992135 : Nat.primeCounting' 471992135 = 24955634 :=
  W854.LastRank19.point 66467 24952935 W854.LastRank19.boundary446 checked1_446.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def offsets1_458 : List (ℕ × ℕ) := [(129516,25273976),(129526,25273977)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def checked1_458 : PLift (W854.LastRank19.Checked 239075328 25261034 offsets1_458) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q478409689 : Nat.primeCounting' 478409689 = 25276675 :=
  W854.LastRank19.point 129516 25273976 W854.LastRank19.boundary458 checked1_458.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q478409708 : Nat.primeCounting' 478409708 = 25276676 :=
  W854.LastRank19.point 129526 25273977 W854.LastRank19.boundary458 checked1_458.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def offsets1_470 : List (ℕ × ℕ) := [(33687,25579250),(33697,25579252)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def checked1_470 : PLift (W854.LastRank19.Checked 242221056 25575869 offsets1_470) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q484509487 : Nat.primeCounting' 484509487 = 25581949 :=
  W854.LastRank19.point 33687 25579250 W854.LastRank19.boundary470 checked1_470.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q484509506 : Nat.primeCounting' 484509506 = 25581951 :=
  W854.LastRank19.point 33697 25579252 W854.LastRank19.boundary470 checked1_470.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def offsets1_481 : List (ℕ × ℕ) := [(50216,25869214),(50225,25869216)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def checked1_481 : PLift (W854.LastRank19.Checked 245104640 25864161 offsets1_481) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q490309712 : Nat.primeCounting' 490309712 = 25871913 :=
  W854.LastRank19.point 50216 25869214 W854.LastRank19.boundary481 checked1_481.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q490309731 : Nat.primeCounting' 490309731 = 25871915 :=
  W854.LastRank19.point 50225 25869216 W854.LastRank19.boundary481 checked1_481.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def offsets1_491 : List (ℕ × ℕ) := [(183424,26144347),(183434,26144350)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def checked1_491 : PLift (W854.LastRank19.Checked 247726080 26126116 offsets1_491) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q495819009 : Nat.primeCounting' 495819009 = 26147046 :=
  W854.LastRank19.point 183424 26144347 W854.LastRank19.boundary491 checked1_491.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q495819028 : Nat.primeCounting' 495819028 = 26147049 :=
  W854.LastRank19.point 183434 26144350 W854.LastRank19.boundary491 checked1_491.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def offsets1_501 : List (ℕ × ℕ) := [(175748,26405429),(175757,26405431)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def checked1_501 : PLift (W854.LastRank19.Checked 250347520 26387880 offsets1_501) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q501046536 : Nat.primeCounting' 501046536 = 26408128 :=
  W854.LastRank19.point 175748 26405429 W854.LastRank19.boundary501 checked1_501.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q501046555 : Nat.primeCounting' 501046555 = 26408130 :=
  W854.LastRank19.point 175757 26405431 W854.LastRank19.boundary501 checked1_501.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def offsets1_511 : List (ℕ × ℕ) := [(34596,26652494),(34606,26652496)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def checked1_511 : PLift (W854.LastRank19.Checked 252968960 26648991 offsets1_511) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q506007113 : Nat.primeCounting' 506007113 = 26655193 :=
  W854.LastRank19.point 34596 26652494 W854.LastRank19.boundary511 checked1_511.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q506007132 : Nat.primeCounting' 506007132 = 26655195 :=
  W854.LastRank19.point 34606 26652496 W854.LastRank19.boundary511 checked1_511.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def offsets1_520 : List (ℕ × ℕ) := [(22408,26886477),(22418,26886478)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def checked1_520 : PLift (W854.LastRank19.Checked 255328256 26884254 offsets1_520) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q510701329 : Nat.primeCounting' 510701329 = 26889176 :=
  W854.LastRank19.point 22408 26886477 W854.LastRank19.boundary520 checked1_520.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q510701348 : Nat.primeCounting' 510701348 = 26889177 :=
  W854.LastRank19.point 22418 26886478 W854.LastRank19.boundary520 checked1_520.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def offsets1_528 : List (ℕ × ℕ) := [(148095,27107733),(148104,27107736)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def checked1_528 : PLift (W854.LastRank19.Checked 257425408 27093048 offsets1_528) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q515147006 : Nat.primeCounting' 515147006 = 27110432 :=
  W854.LastRank19.point 148095 27107733 W854.LastRank19.boundary528 checked1_528.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q515147025 : Nat.primeCounting' 515147025 = 27110435 :=
  W854.LastRank19.point 148104 27107736 W854.LastRank19.boundary528 checked1_528.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def offsets1_536 : List (ℕ × ℕ) := [(152894,27317631),(152903,27317633)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def checked1_536 : PLift (W854.LastRank19.Checked 259522560 27302348 offsets1_536) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q519350908 : Nat.primeCounting' 519350908 = 27320330 :=
  W854.LastRank19.point 152894 27317631 W854.LastRank19.boundary536 checked1_536.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q519350927 : Nat.primeCounting' 519350927 = 27320332 :=
  W854.LastRank19.point 152903 27317633 W854.LastRank19.boundary536 checked1_536.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def offsets1_544 : List (ℕ × ℕ) := [(49763,27516301),(49773,27516302)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def checked1_544 : PLift (W854.LastRank19.Checked 261619712 27511288 offsets1_544) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q523338951 : Nat.primeCounting' 523338951 = 27519000 :=
  W854.LastRank19.point 49763 27516301 W854.LastRank19.boundary544 checked1_544.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q523338970 : Nat.primeCounting' 523338970 = 27519001 :=
  W854.LastRank19.point 49773 27516302 W854.LastRank19.boundary544 checked1_544.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def offsets1_551 : List (ℕ × ℕ) := [(102111,27704104),(102120,27704106)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def checked1_551 : PLift (W854.LastRank19.Checked 263454720 27694046 offsets1_551) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q527113662 : Nat.primeCounting' 527113662 = 27706803 :=
  W854.LastRank19.point 102111 27704104 W854.LastRank19.boundary551 checked1_551.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q527113681 : Nat.primeCounting' 527113681 = 27706805 :=
  W854.LastRank19.point 102120 27704106 W854.LastRank19.boundary551 checked1_551.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def offsets1_558 : List (ℕ × ℕ) := [(51241,27881959),(51250,27881960)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def checked1_558 : PLift (W854.LastRank19.Checked 265289728 27876901 offsets1_558) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q530681938 : Nat.primeCounting' 530681938 = 27884658 :=
  W854.LastRank19.point 51241 27881959 W854.LastRank19.boundary558 checked1_558.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q530681957 : Nat.primeCounting' 530681957 = 27884659 :=
  W854.LastRank19.point 51250 27881960 W854.LastRank19.boundary558 checked1_558.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def offsets1_564 : List (ℕ × ℕ) := [(167990,28050065),(167999,28050066)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def checked1_564 : PLift (W854.LastRank19.Checked 266862592 28033300 offsets1_564) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q534061164 : Nat.primeCounting' 534061164 = 28052764 :=
  W854.LastRank19.point 167990 28050065 W854.LastRank19.boundary564 checked1_564.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q534061183 : Nat.primeCounting' 534061183 = 28052765 :=
  W854.LastRank19.point 167999 28050066 W854.LastRank19.boundary564 checked1_564.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def offsets1_570 : List (ℕ × ℕ) := [(192133,28209152),(192142,28209153)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def checked1_570 : PLift (W854.LastRank19.Checked 268435456 28190051 offsets1_570) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q537255178 : Nat.primeCounting' 537255178 = 28211851 :=
  W854.LastRank19.point 192133 28209152 W854.LastRank19.boundary570 checked1_570.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q537255197 : Nat.primeCounting' 537255197 = 28211852 :=
  W854.LastRank19.point 192142 28209153 W854.LastRank19.boundary570 checked1_570.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def offsets1_576 : List (ℕ × ℕ) := [(130595,28359435),(130605,28359436)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def checked1_576 : PLift (W854.LastRank19.Checked 270008320 28346480 offsets1_576) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q540277831 : Nat.primeCounting' 540277831 = 28362134 :=
  W854.LastRank19.point 130595 28359435 W854.LastRank19.boundary576 checked1_576.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q540277850 : Nat.primeCounting' 540277850 = 28362135 :=
  W854.LastRank19.point 130605 28359436 W854.LastRank19.boundary576 checked1_576.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def offsets1_581 : List (ℕ × ℕ) := [(247564,28501296),(247573,28501297)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def checked1_581 : PLift (W854.LastRank19.Checked 271319040 28476711 offsets1_581) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q543133208 : Nat.primeCounting' 543133208 = 28503995 :=
  W854.LastRank19.point 247564 28501296 W854.LastRank19.boundary581 checked1_581.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q543133227 : Nat.primeCounting' 543133227 = 28503996 :=
  W854.LastRank19.point 247573 28501297 W854.LastRank19.boundary581 checked1_581.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def offsets1_587 : List (ℕ × ℕ) := [(22379,28635172),(22389,28635174)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def checked1_587 : PLift (W854.LastRank19.Checked 272891904 28632992 offsets1_587) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q545828567 : Nat.primeCounting' 545828567 = 28637871 :=
  W854.LastRank19.point 22379 28635172 W854.LastRank19.boundary587 checked1_587.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q545828586 : Nat.primeCounting' 545828586 = 28637873 :=
  W854.LastRank19.point 22389 28635174 W854.LastRank19.boundary587 checked1_587.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def offsets1_591 : List (ℕ × ℕ) := [(245635,28761746),(245644,28761747)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def checked1_591 : PLift (W854.LastRank19.Checked 273940480 28737254 offsets1_591) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q548372230 : Nat.primeCounting' 548372230 = 28764445 :=
  W854.LastRank19.point 245635 28761746 W854.LastRank19.boundary591 checked1_591.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q548372249 : Nat.primeCounting' 548372249 = 28764446 :=
  W854.LastRank19.point 245644 28761747 W854.LastRank19.boundary591 checked1_591.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def offsets1_596 : List (ℕ × ℕ) := [(137358,28881417),(137368,28881419)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def checked1_596 : PLift (W854.LastRank19.Checked 275251200 28867720 offsets1_596) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q550777117 : Nat.primeCounting' 550777117 = 28884116 :=
  W854.LastRank19.point 137358 28881417 W854.LastRank19.boundary596 checked1_596.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q550777136 : Nat.primeCounting' 550777136 = 28884118 :=
  W854.LastRank19.point 137368 28881419 W854.LastRank19.boundary596 checked1_596.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def offsets1_600 : List (ℕ × ℕ) := [(225666,28994609),(225676,28994610)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def checked1_600 : PLift (W854.LastRank19.Checked 276299776 28972080 offsets1_600) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q553050885 : Nat.primeCounting' 553050885 = 28997308 :=
  W854.LastRank19.point 225666 28994609 W854.LastRank19.boundary600 checked1_600.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q553050904 : Nat.primeCounting' 553050904 = 28997309 :=
  W854.LastRank19.point 225676 28994610 W854.LastRank19.boundary600 checked1_600.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def offsets1_604 : List (ℕ × ℕ) := [(252405,29101359),(252414,29101361)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def checked1_604 : PLift (W854.LastRank19.Checked 277348352 29076196 offsets1_604) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q555201514 : Nat.primeCounting' 555201514 = 29104058 :=
  W854.LastRank19.point 252405 29101359 W854.LastRank19.boundary604 checked1_604.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q555201533 : Nat.primeCounting' 555201533 = 29104060 :=
  W854.LastRank19.point 252414 29101361 W854.LastRank19.boundary604 checked1_604.down

end W854.BasinRanks

#print axioms W854.BasinRanks.q555201533
