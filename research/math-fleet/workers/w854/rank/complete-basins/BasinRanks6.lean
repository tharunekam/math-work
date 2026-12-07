import W854Original19

/-! W854 uses the original accepted sieve boundaries from stock run 47722870712.
The segmented sieve and popcount are due to @tushargupta-hy. -/

namespace W854.BasinRanks

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def offsets0_307 : List (ℕ × ℕ) := [(247754,9049486),(247763,9049487)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def checked0_307 : PLift (W854.SingleRank18.Checked 80478208 9023431 offsets0_307) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q161451925 : Nat.primeCounting' 161451925 = 9051287 :=
  W854.SingleRank18.point 247754 9049486 W854.SingleRank18.boundary307 checked0_307.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q161451943 : Nat.primeCounting' 161451943 = 9051288 :=
  W854.SingleRank18.point 247763 9049487 W854.SingleRank18.boundary307 checked0_307.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def offsets0_311 : List (ℕ × ℕ) := [(173988,9152654),(173998,9152656)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def checked0_311 : PLift (W854.SingleRank18.Checked 81526784 9134172 offsets0_311) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q163401545 : Nat.primeCounting' 163401545 = 9154455 :=
  W854.SingleRank18.point 173988 9152654 W854.SingleRank18.boundary311 checked0_311.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q163401564 : Nat.primeCounting' 163401564 = 9154457 :=
  W854.SingleRank18.point 173998 9152656 W854.SingleRank18.boundary311 checked0_311.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def offsets0_316 : List (ℕ × ℕ) := [(89327,9282091),(89336,9282094)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def checked0_316 : PLift (W854.SingleRank18.Checked 82837504 9272655 offsets0_316) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q165853663 : Nat.primeCounting' 165853663 = 9283892 :=
  W854.SingleRank18.point 89327 9282091 W854.SingleRank18.boundary316 checked0_316.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q165853681 : Nat.primeCounting' 165853681 = 9283895 :=
  W854.SingleRank18.point 89336 9282094 W854.SingleRank18.boundary316 checked0_316.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def offsets0_324 : List (ℕ × ℕ) := [(85629,9503418),(85638,9503420)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def checked0_324 : PLift (W854.SingleRank18.Checked 84934656 9494420 offsets0_324) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q170040571 : Nat.primeCounting' 170040571 = 9505219 :=
  W854.SingleRank18.point 85629 9503418 W854.SingleRank18.boundary324 checked0_324.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q170040589 : Nat.primeCounting' 170040589 = 9505221 :=
  W854.SingleRank18.point 85638 9503420 W854.SingleRank18.boundary324 checked0_324.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def offsets0_331 : List (ℕ × ℕ) := [(242564,9713660),(242573,9713663)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def checked0_331 : PLift (W854.SingleRank18.Checked 86769664 9688130 offsets0_331) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q174024457 : Nat.primeCounting' 174024457 = 9715461 :=
  W854.SingleRank18.point 242564 9713660 W854.SingleRank18.boundary331 checked0_331.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q174024475 : Nat.primeCounting' 174024475 = 9715464 :=
  W854.SingleRank18.point 242573 9713663 W854.SingleRank18.boundary331 checked0_331.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def offsets0_339 : List (ℕ × ℕ) := [(37590,9913069),(37599,9913071),(226847,9933141),(226856,9933144)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def checked0_339 : PLift (W854.SingleRank18.Checked 88866816 9909116 offsets0_339) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q177808813 : Nat.primeCounting' 177808813 = 9914870 :=
  W854.SingleRank18.point 37590 9913069 W854.SingleRank18.boundary339 checked0_339.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q177808831 : Nat.primeCounting' 177808831 = 9914872 :=
  W854.SingleRank18.point 37599 9913071 W854.SingleRank18.boundary339 checked0_339.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q178187326 : Nat.primeCounting' 178187326 = 9934942 :=
  W854.SingleRank18.point 226847 9933141 W854.SingleRank18.boundary339 checked0_339.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q178187345 : Nat.primeCounting' 178187345 = 9934945 :=
  W854.SingleRank18.point 226856 9933144 W854.SingleRank18.boundary339 checked0_339.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def offsets0_345 : List (ℕ × ℕ) := [(259407,10101896),(259416,10101898)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def checked0_345 : PLift (W854.SingleRank18.Checked 90439680 10074683 offsets0_345) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q181398175 : Nat.primeCounting' 181398175 = 10103697 :=
  W854.SingleRank18.point 259407 10101896 W854.SingleRank18.boundary345 checked0_345.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q181398193 : Nat.primeCounting' 181398193 = 10103699 :=
  W854.SingleRank18.point 259416 10101898 W854.SingleRank18.boundary345 checked0_345.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def offsets0_352 : List (ℕ × ℕ) := [(123833,10280522),(123842,10280523)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def checked0_352 : PLift (W854.SingleRank18.Checked 92274688 10267410 offsets0_352) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q184797043 : Nat.primeCounting' 184797043 = 10282323 :=
  W854.SingleRank18.point 123833 10280522 W854.SingleRank18.boundary352 checked0_352.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q184797061 : Nat.primeCounting' 184797061 = 10282324 :=
  W854.SingleRank18.point 123842 10280523 W854.SingleRank18.boundary352 checked0_352.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def offsets0_358 : List (ℕ × ℕ) := [(158603,10449402),(158612,10449403)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def checked0_358 : PLift (W854.SingleRank18.Checked 93847552 10432713 offsets0_358) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q188012311 : Nat.primeCounting' 188012311 = 10451203 :=
  W854.SingleRank18.point 158603 10449402 W854.SingleRank18.boundary358 checked0_358.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q188012329 : Nat.primeCounting' 188012329 = 10451204 :=
  W854.SingleRank18.point 158612 10449403 W854.SingleRank18.boundary358 checked0_358.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def offsets0_364 : List (ℕ × ℕ) := [(105659,10608722),(105668,10608723)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def checked0_364 : PLift (W854.SingleRank18.Checked 95420416 10597718 offsets0_364) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q191052151 : Nat.primeCounting' 191052151 = 10610523 :=
  W854.SingleRank18.point 105659 10608722 W854.SingleRank18.boundary364 checked0_364.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q191052169 : Nat.primeCounting' 191052169 = 10610524 :=
  W854.SingleRank18.point 105668 10608723 W854.SingleRank18.boundary364 checked0_364.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def offsets0_368 : List (ℕ × ℕ) := [(39297,10711650),(39307,10711653)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def checked0_368 : PLift (W854.SingleRank18.Checked 96468992 10707474 offsets0_368) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q193016579 : Nat.primeCounting' 193016579 = 10713451 :=
  W854.SingleRank18.point 39297 10711650 W854.SingleRank18.boundary368 checked0_368.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q193016598 : Nat.primeCounting' 193016598 = 10713454 :=
  W854.SingleRank18.point 39307 10711653 W854.SingleRank18.boundary368 checked0_368.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def offsets0_369 : List (ℕ × ℕ) := [(228819,10759060),(228828,10759061)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def checked0_369 : PLift (W854.SingleRank18.Checked 96731136 10734885 offsets0_369) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q193919911 : Nat.primeCounting' 193919911 = 10760861 :=
  W854.SingleRank18.point 228819 10759060 W854.SingleRank18.boundary369 checked0_369.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q193919929 : Nat.primeCounting' 193919929 = 10760862 :=
  W854.SingleRank18.point 228828 10759061 W854.SingleRank18.boundary369 checked0_369.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def offsets0_375 : List (ℕ × ℕ) := [(8997,10900741),(9006,10900743)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def checked0_375 : PLift (W854.SingleRank18.Checked 98304000 10899790 offsets0_375) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q196625995 : Nat.primeCounting' 196625995 = 10902542 :=
  W854.SingleRank18.point 8997 10900741 W854.SingleRank18.boundary375 checked0_375.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q196626013 : Nat.primeCounting' 196626013 = 10902544 :=
  W854.SingleRank18.point 9006 10900743 W854.SingleRank18.boundary375 checked0_375.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def offsets0_379 : List (ℕ × ℕ) := [(235559,11034003),(235568,11034006)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def checked0_379 : PLift (W854.SingleRank18.Checked 99352576 11009434 offsets0_379) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q199176271 : Nat.primeCounting' 199176271 = 11035804 :=
  W854.SingleRank18.point 235559 11034003 W854.SingleRank18.boundary379 checked0_379.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q199176289 : Nat.primeCounting' 199176289 = 11035807 :=
  W854.SingleRank18.point 235568 11034006 W854.SingleRank18.boundary379 checked0_379.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def offsets0_384 : List (ℕ × ℕ) := [(124197,11159505),(124206,11159507)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def checked0_384 : PLift (W854.SingleRank18.Checked 100663296 11146579 offsets0_384) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q201574987 : Nat.primeCounting' 201574987 = 11161306 :=
  W854.SingleRank18.point 124197 11159505 W854.SingleRank18.boundary384 checked0_384.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q201575005 : Nat.primeCounting' 201575005 = 11161308 :=
  W854.SingleRank18.point 124206 11159507 W854.SingleRank18.boundary384 checked0_384.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def offsets0_388 : List (ℕ × ℕ) := [(205139,11277635),(205148,11277637)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def checked0_388 : PLift (W854.SingleRank18.Checked 101711872 11256254 offsets0_388) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q203834023 : Nat.primeCounting' 203834023 = 11279436 :=
  W854.SingleRank18.point 205139 11277635 W854.SingleRank18.boundary388 checked0_388.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q203834041 : Nat.primeCounting' 203834041 = 11279438 :=
  W854.SingleRank18.point 205148 11277637 W854.SingleRank18.boundary388 checked0_388.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def offsets0_392 : List (ℕ × ℕ) := [(219733,11388766),(219742,11388769)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def checked0_392 : PLift (W854.SingleRank18.Checked 102760448 11365851 offsets0_392) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q205960363 : Nat.primeCounting' 205960363 = 11390567 :=
  W854.SingleRank18.point 219733 11388766 W854.SingleRank18.boundary392 checked0_392.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q205960381 : Nat.primeCounting' 205960381 = 11390570 :=
  W854.SingleRank18.point 219742 11388769 W854.SingleRank18.boundary392 checked0_392.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def offsets0_396 : List (ℕ × ℕ) := [(95101,11485404),(95110,11485406),(171327,11493331),(171336,11493334)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def checked0_396 : PLift (W854.SingleRank18.Checked 103809024 11475437 offsets0_396) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q207808250 : Nat.primeCounting' 207808250 = 11487205 :=
  W854.SingleRank18.point 95101 11485404 W854.SingleRank18.boundary396 checked0_396.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q207808269 : Nat.primeCounting' 207808269 = 11487207 :=
  W854.SingleRank18.point 95110 11485406 W854.SingleRank18.boundary396 checked0_396.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q207960703 : Nat.primeCounting' 207960703 = 11495132 :=
  W854.SingleRank18.point 171327 11493331 W854.SingleRank18.boundary396 checked0_396.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q207960721 : Nat.primeCounting' 207960721 = 11495135 :=
  W854.SingleRank18.point 171336 11493334 W854.SingleRank18.boundary396 checked0_396.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def offsets0_400 : List (ℕ × ℕ) := [(63845,11591616),(63854,11591619)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def checked0_400 : PLift (W854.SingleRank18.Checked 104857600 11584957 offsets0_400) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q209842891 : Nat.primeCounting' 209842891 = 11593417 :=
  W854.SingleRank18.point 63845 11591616 W854.SingleRank18.boundary400 checked0_400.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q209842909 : Nat.primeCounting' 209842909 = 11593420 :=
  W854.SingleRank18.point 63854 11591619 W854.SingleRank18.boundary400 checked0_400.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def offsets0_403 : List (ℕ × ℕ) := [(161969,11683871),(161978,11683874)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def checked0_403 : PLift (W854.SingleRank18.Checked 105644032 11666904 offsets0_403) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q211612003 : Nat.primeCounting' 211612003 = 11685672 :=
  W854.SingleRank18.point 161969 11683871 W854.SingleRank18.boundary403 checked0_403.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q211612021 : Nat.primeCounting' 211612021 = 11685675 :=
  W854.SingleRank18.point 161978 11683874 W854.SingleRank18.boundary403 checked0_403.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def offsets0_406 : List (ℕ × ℕ) := [(205841,11770419),(205850,11770421)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def checked0_406 : PLift (W854.SingleRank18.Checked 106430464 11748854 offsets0_406) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q213272611 : Nat.primeCounting' 213272611 = 11772220 :=
  W854.SingleRank18.point 205841 11770419 W854.SingleRank18.boundary406 checked0_406.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q213272629 : Nat.primeCounting' 213272629 = 11772222 :=
  W854.SingleRank18.point 205850 11770421 W854.SingleRank18.boundary406 checked0_406.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def offsets0_409 : List (ℕ × ℕ) := [(198341,11851557),(198350,11851559)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def checked0_409 : PLift (W854.SingleRank18.Checked 107216896 11830775 offsets0_409) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q214830475 : Nat.primeCounting' 214830475 = 11853358 :=
  W854.SingleRank18.point 198341 11851557 W854.SingleRank18.boundary409 checked0_409.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q214830493 : Nat.primeCounting' 214830493 = 11853360 :=
  W854.SingleRank18.point 198350 11851559 W854.SingleRank18.boundary409 checked0_409.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def offsets0_412 : List (ℕ × ℕ) := [(142151,11927816),(142160,11927817)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def checked0_412 : PLift (W854.SingleRank18.Checked 108003328 11912933 offsets0_412) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q216290959 : Nat.primeCounting' 216290959 = 11929617 :=
  W854.SingleRank18.point 142151 11927816 W854.SingleRank18.boundary412 checked0_412.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q216290977 : Nat.primeCounting' 216290977 = 11929618 :=
  W854.SingleRank18.point 142160 11927817 W854.SingleRank18.boundary412 checked0_412.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def offsets0_415 : List (ℕ × ℕ) := [(42041,11999137),(42050,11999139)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def checked0_415 : PLift (W854.SingleRank18.Checked 108789760 11994820 offsets0_415) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q217663603 : Nat.primeCounting' 217663603 = 12000938 :=
  W854.SingleRank18.point 42041 11999137 W854.SingleRank18.boundary415 checked0_415.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q217663621 : Nat.primeCounting' 217663621 = 12000940 :=
  W854.SingleRank18.point 42050 11999139 W854.SingleRank18.boundary415 checked0_415.down

end W854.BasinRanks

#print axioms W854.BasinRanks.q217663621
