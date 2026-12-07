import W854Original19

/-! W854 uses the original accepted sieve boundaries from stock run 47722870712.
The segmented sieve and popcount are due to @tushargupta-hy. -/

namespace W854.BasinRanks

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def offsets0_417 : List (ℕ × ℕ) := [(159651,12066017),(159660,12066018)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def checked0_417 : PLift (W854.SingleRank18.Checked 109314048 12049350 offsets0_417) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q218947399 : Nat.primeCounting' 218947399 = 12067818 :=
  W854.SingleRank18.point 159651 12066017 W854.SingleRank18.boundary417 checked0_417.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q218947417 : Nat.primeCounting' 218947417 = 12067819 :=
  W854.SingleRank18.point 159660 12066018 W854.SingleRank18.boundary417 checked0_417.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def offsets0_419 : List (ℕ × ℕ) := [(237274,12128597),(237283,12128600)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def checked0_419 : PLift (W854.SingleRank18.Checked 109838336 12103958 offsets0_419) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q220151221 : Nat.primeCounting' 220151221 = 12130398 :=
  W854.SingleRank18.point 237274 12128597 W854.SingleRank18.boundary419 checked0_419.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q220151239 : Nat.primeCounting' 220151239 = 12130401 :=
  W854.SingleRank18.point 237283 12128600 W854.SingleRank18.boundary419 checked0_419.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def offsets0_422 : List (ℕ × ℕ) := [(14080,12187221),(14089,12187223)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def checked0_422 : PLift (W854.SingleRank18.Checked 110624768 12185723 offsets0_422) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q221277697 : Nat.primeCounting' 221277697 = 12189022 :=
  W854.SingleRank18.point 14080 12187221 W854.SingleRank18.boundary422 checked0_422.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q221277715 : Nat.primeCounting' 221277715 = 12189024 :=
  W854.SingleRank18.point 14089 12187223 W854.SingleRank18.boundary422 checked0_422.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def offsets0_424 : List (ℕ × ℕ) := [(17399,12242170),(17408,12242173),(105722,12251300),(105732,12251301)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def checked0_424 : PLift (W854.SingleRank18.Checked 111149056 12240390 offsets0_424) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q222332911 : Nat.primeCounting' 222332911 = 12243971 :=
  W854.SingleRank18.point 17399 12242170 W854.SingleRank18.boundary424 checked0_424.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q222332929 : Nat.primeCounting' 222332929 = 12243974 :=
  W854.SingleRank18.point 17408 12242173 W854.SingleRank18.boundary424 checked0_424.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q222509557 : Nat.primeCounting' 222509557 = 12253101 :=
  W854.SingleRank18.point 105722 12251300 W854.SingleRank18.boundary424 checked0_424.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q222509576 : Nat.primeCounting' 222509576 = 12253102 :=
  W854.SingleRank18.point 105732 12251301 W854.SingleRank18.boundary424 checked0_424.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def offsets0_425 : List (ℕ × ℕ) := [(249796,12293807),(249805,12293810)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def checked0_425 : PLift (W854.SingleRank18.Checked 111411200 12267636 offsets0_425) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q223321993 : Nat.primeCounting' 223321993 = 12295608 :=
  W854.SingleRank18.point 249796 12293807 W854.SingleRank18.boundary425 checked0_425.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q223322011 : Nat.primeCounting' 223322011 = 12295611 :=
  W854.SingleRank18.point 249805 12293810 W854.SingleRank18.boundary425 checked0_425.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def offsets0_427 : List (ℕ × ℕ) := [(190232,12342181),(190241,12342183)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def checked0_427 : PLift (W854.SingleRank18.Checked 111935488 12322329 offsets0_427) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q224251441 : Nat.primeCounting' 224251441 = 12343982 :=
  W854.SingleRank18.point 190232 12342181 W854.SingleRank18.boundary427 checked0_427.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q224251459 : Nat.primeCounting' 224251459 = 12343984 :=
  W854.SingleRank18.point 190241 12342183 W854.SingleRank18.boundary427 checked0_427.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def offsets0_429 : List (ℕ × ℕ) := [(101319,12387431),(101328,12387432)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def checked0_429 : PLift (W854.SingleRank18.Checked 112459776 12376836 offsets0_429) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q225122191 : Nat.primeCounting' 225122191 = 12389232 :=
  W854.SingleRank18.point 101319 12387431 W854.SingleRank18.boundary429 checked0_429.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q225122209 : Nat.primeCounting' 225122209 = 12389233 :=
  W854.SingleRank18.point 101328 12387432 W854.SingleRank18.boundary429 checked0_429.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def offsets0_430 : List (ℕ × ℕ) := [(246416,12429651),(246425,12429652)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def checked0_430 : PLift (W854.SingleRank18.Checked 112721920 12404042 offsets0_430) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q225936673 : Nat.primeCounting' 225936673 = 12431452 :=
  W854.SingleRank18.point 246416 12429651 W854.SingleRank18.boundary430 checked0_430.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q225936691 : Nat.primeCounting' 225936691 = 12431453 :=
  W854.SingleRank18.point 246425 12429652 W854.SingleRank18.boundary430 checked0_430.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def offsets0_432 : List (ℕ × ℕ) := [(102108,12469165),(102117,12469168)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def checked0_432 : PLift (W854.SingleRank18.Checked 113246208 12458576 offsets0_432) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q226696633 : Nat.primeCounting' 226696633 = 12470966 :=
  W854.SingleRank18.point 102108 12469165 W854.SingleRank18.boundary432 checked0_432.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q226696651 : Nat.primeCounting' 226696651 = 12470969 :=
  W854.SingleRank18.point 102117 12469168 W854.SingleRank18.boundary432 checked0_432.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def offsets0_433 : List (ℕ × ℕ) := [(195590,12506221),(195599,12506223)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def checked0_433 : PLift (W854.SingleRank18.Checked 113508352 12485830 offsets0_433) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q227407885 : Nat.primeCounting' 227407885 = 12508022 :=
  W854.SingleRank18.point 195590 12506221 W854.SingleRank18.boundary433 checked0_433.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q227407903 : Nat.primeCounting' 227407903 = 12508024 :=
  W854.SingleRank18.point 195599 12506223 W854.SingleRank18.boundary433 checked0_433.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def offsets0_435 : List (ℕ × ℕ) := [(4815,12540596),(4824,12540598)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def checked0_435 : PLift (W854.SingleRank18.Checked 114032640 12540113 offsets0_435) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q228074911 : Nat.primeCounting' 228074911 = 12542397 :=
  W854.SingleRank18.point 4815 12540596 W854.SingleRank18.boundary435 checked0_435.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q228074929 : Nat.primeCounting' 228074929 = 12542399 :=
  W854.SingleRank18.point 4824 12540598 W854.SingleRank18.boundary435 checked0_435.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def offsets0_436 : List (ℕ × ℕ) := [(52046,12572943),(52055,12572944)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def checked0_436 : PLift (W854.SingleRank18.Checked 114294784 12567430 offsets0_436) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q228693661 : Nat.primeCounting' 228693661 = 12574744 :=
  W854.SingleRank18.point 52046 12572943 W854.SingleRank18.boundary436 checked0_436.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q228693679 : Nat.primeCounting' 228693679 = 12574745 :=
  W854.SingleRank18.point 52055 12572944 W854.SingleRank18.boundary436 checked0_436.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def offsets0_437 : List (ℕ × ℕ) := [(81016,12603081),(81025,12603082)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def checked0_437 : PLift (W854.SingleRank18.Checked 114556928 12594767 offsets0_437) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q229275889 : Nat.primeCounting' 229275889 = 12604882 :=
  W854.SingleRank18.point 81016 12603081 W854.SingleRank18.boundary437 checked0_437.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q229275907 : Nat.primeCounting' 229275907 = 12604883 :=
  W854.SingleRank18.point 81025 12603082 W854.SingleRank18.boundary437 checked0_437.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def offsets0_438 : List (ℕ × ℕ) := [(90114,12631301),(90123,12631303)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def checked0_438 : PLift (W854.SingleRank18.Checked 114819072 12621856 offsets0_438) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q229818373 : Nat.primeCounting' 229818373 = 12633102 :=
  W854.SingleRank18.point 90114 12631301 W854.SingleRank18.boundary438 checked0_438.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q229818391 : Nat.primeCounting' 229818391 = 12633104 :=
  W854.SingleRank18.point 90123 12631303 W854.SingleRank18.boundary438 checked0_438.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def offsets0_439 : List (ℕ × ℕ) := [(81950,12657688),(81959,12657689)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def checked0_439 : PLift (W854.SingleRank18.Checked 115081216 12649193 offsets0_439) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q230326333 : Nat.primeCounting' 230326333 = 12659489 :=
  W854.SingleRank18.point 81950 12657688 W854.SingleRank18.boundary439 checked0_439.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q230326351 : Nat.primeCounting' 230326351 = 12659490 :=
  W854.SingleRank18.point 81959 12657689 W854.SingleRank18.boundary439 checked0_439.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def offsets0_440 : List (ℕ × ℕ) := [(57289,12682502),(57298,12682503)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def checked0_440 : PLift (W854.SingleRank18.Checked 115343360 12676505 offsets0_440) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q230801299 : Nat.primeCounting' 230801299 = 12684303 :=
  W854.SingleRank18.point 57289 12682502 W854.SingleRank18.boundary440 checked0_440.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q230801317 : Nat.primeCounting' 230801317 = 12684304 :=
  W854.SingleRank18.point 57298 12682503 W854.SingleRank18.boundary440 checked0_440.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def offsets0_441 : List (ℕ × ℕ) := [(18471,12705676),(18480,12705677),(227037,12727406),(227046,12727409)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def checked0_441 : PLift (W854.SingleRank18.Checked 115605504 12703738 offsets0_441) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q231247951 : Nat.primeCounting' 231247951 = 12707477 :=
  W854.SingleRank18.point 18471 12705676 W854.SingleRank18.boundary441 checked0_441.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q231247969 : Nat.primeCounting' 231247969 = 12707478 :=
  W854.SingleRank18.point 18480 12705677 W854.SingleRank18.boundary441 checked0_441.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q231665083 : Nat.primeCounting' 231665083 = 12729207 :=
  W854.SingleRank18.point 227037 12727406 W854.SingleRank18.boundary441 checked0_441.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q231665101 : Nat.primeCounting' 231665101 = 12729210 :=
  W854.SingleRank18.point 227046 12727409 W854.SingleRank18.boundary441 checked0_441.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def offsets0_442 : List (ℕ × ℕ) := [(160472,12747641),(160481,12747643)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def checked0_442 : PLift (W854.SingleRank18.Checked 115867648 12731021 offsets0_442) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q232056241 : Nat.primeCounting' 232056241 = 12749442 :=
  W854.SingleRank18.point 160472 12747641 W854.SingleRank18.boundary442 checked0_442.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q232056259 : Nat.primeCounting' 232056259 = 12749444 :=
  W854.SingleRank18.point 160481 12747643 W854.SingleRank18.boundary442 checked0_442.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def offsets0_443 : List (ℕ × ℕ) := [(80434,12766494),(80443,12766496),(250111,12784094),(250120,12784095)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def checked0_443 : PLift (W854.SingleRank18.Checked 116129792 12758182 offsets0_443) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q232420453 : Nat.primeCounting' 232420453 = 12768295 :=
  W854.SingleRank18.point 80434 12766494 W854.SingleRank18.boundary443 checked0_443.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q232420471 : Nat.primeCounting' 232420471 = 12768297 :=
  W854.SingleRank18.point 80443 12766496 W854.SingleRank18.boundary443 checked0_443.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q232759807 : Nat.primeCounting' 232759807 = 12785895 :=
  W854.SingleRank18.point 250111 12784094 W854.SingleRank18.boundary443 checked0_443.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q232759825 : Nat.primeCounting' 232759825 = 12785896 :=
  W854.SingleRank18.point 250120 12784095 W854.SingleRank18.boundary443 checked0_443.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def offsets0_444 : List (ℕ × ℕ) := [(146367,12800528),(146376,12800529)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def checked0_444 : PLift (W854.SingleRank18.Checked 116391936 12785363 offsets0_444) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q233076607 : Nat.primeCounting' 233076607 = 12802329 :=
  W854.SingleRank18.point 146367 12800528 W854.SingleRank18.boundary444 checked0_444.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q233076625 : Nat.primeCounting' 233076625 = 12802330 :=
  W854.SingleRank18.point 146376 12800529 W854.SingleRank18.boundary444 checked0_444.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def offsets0_445 : List (ℕ × ℕ) := [(32129,12815774),(32138,12815776),(169352,12830056),(169361,12830057)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def checked0_445 : PLift (W854.SingleRank18.Checked 116654080 12812452 offsets0_445) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q233372419 : Nat.primeCounting' 233372419 = 12817575 :=
  W854.SingleRank18.point 32129 12815774 W854.SingleRank18.boundary445 checked0_445.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q233372437 : Nat.primeCounting' 233372437 = 12817577 :=
  W854.SingleRank18.point 32138 12815776 W854.SingleRank18.boundary445 checked0_445.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q233646865 : Nat.primeCounting' 233646865 = 12831857 :=
  W854.SingleRank18.point 169352 12830056 W854.SingleRank18.boundary445 checked0_445.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q233646883 : Nat.primeCounting' 233646883 = 12831858 :=
  W854.SingleRank18.point 169361 12830057 W854.SingleRank18.boundary445 checked0_445.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def offsets0_446 : List (ℕ × ℕ) := [(35737,12843207),(35746,12843208),(154096,12855496),(154105,12855498)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def checked0_446 : PLift (W854.SingleRank18.Checked 116916224 12839570 offsets0_446) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q233903923 : Nat.primeCounting' 233903923 = 12845008 :=
  W854.SingleRank18.point 35737 12843207 W854.SingleRank18.boundary446 checked0_446.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q233903941 : Nat.primeCounting' 233903941 = 12845009 :=
  W854.SingleRank18.point 35746 12843208 W854.SingleRank18.boundary446 checked0_446.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q234140641 : Nat.primeCounting' 234140641 = 12857297 :=
  W854.SingleRank18.point 154096 12855496 W854.SingleRank18.boundary446 checked0_446.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q234140659 : Nat.primeCounting' 234140659 = 12857299 :=
  W854.SingleRank18.point 154105 12855498 W854.SingleRank18.boundary446 checked0_446.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def offsets0_447 : List (ℕ × ℕ) := [(2553,12866968),(2562,12866970),(105810,12877675),(105819,12877676),(202164,12887751),(202173,12887754)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def checked0_447 : PLift (W854.SingleRank18.Checked 117178368 12866704 offsets0_447) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q234361843 : Nat.primeCounting' 234361843 = 12868769 :=
  W854.SingleRank18.point 2553 12866968 W854.SingleRank18.boundary447 checked0_447.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q234361861 : Nat.primeCounting' 234361861 = 12868771 :=
  W854.SingleRank18.point 2562 12866970 W854.SingleRank18.boundary447 checked0_447.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q234568357 : Nat.primeCounting' 234568357 = 12879476 :=
  W854.SingleRank18.point 105810 12877675 W854.SingleRank18.boundary447 checked0_447.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q234568375 : Nat.primeCounting' 234568375 = 12879477 :=
  W854.SingleRank18.point 105819 12877676 W854.SingleRank18.boundary447 checked0_447.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q234761065 : Nat.primeCounting' 234761065 = 12889552 :=
  W854.SingleRank18.point 202164 12887751 W854.SingleRank18.boundary447 checked0_447.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q234761083 : Nat.primeCounting' 234761083 = 12889555 :=
  W854.SingleRank18.point 202173 12887754 W854.SingleRank18.boundary447 checked0_447.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def offsets0_448 : List (ℕ × ℕ) := [(30713,12897201),(30722,12897203),(115763,12906101),(115772,12906103),(195854,12914396),(195863,12914398)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def checked0_448 : PLift (W854.SingleRank18.Checked 117440512 12894054 offsets0_448) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q234942451 : Nat.primeCounting' 234942451 = 12899002 :=
  W854.SingleRank18.point 30713 12897201 W854.SingleRank18.boundary448 checked0_448.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q234942469 : Nat.primeCounting' 234942469 = 12899004 :=
  W854.SingleRank18.point 30722 12897203 W854.SingleRank18.boundary448 checked0_448.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q235112551 : Nat.primeCounting' 235112551 = 12907902 :=
  W854.SingleRank18.point 115763 12906101 W854.SingleRank18.boundary448 checked0_448.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q235112569 : Nat.primeCounting' 235112569 = 12907904 :=
  W854.SingleRank18.point 115772 12906103 W854.SingleRank18.boundary448 checked0_448.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q235272733 : Nat.primeCounting' 235272733 = 12916197 :=
  W854.SingleRank18.point 195854 12914396 W854.SingleRank18.boundary448 checked0_448.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q235272751 : Nat.primeCounting' 235272751 = 12916199 :=
  W854.SingleRank18.point 195863 12914398 W854.SingleRank18.boundary448 checked0_448.down

end W854.BasinRanks

#print axioms W854.BasinRanks.q235272751
