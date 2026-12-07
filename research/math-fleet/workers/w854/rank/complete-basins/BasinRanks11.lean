import W854Original19

/-! W854 uses the original accepted sieve boundaries from stock run 47722870712.
The segmented sieve and popcount are due to @tushargupta-hy. -/

namespace W854.BasinRanks

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def offsets1_657 : List (ℕ × ℕ) := [(215634,30476016),(215644,30476019)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def checked1_657 : PLift (W854.LastRank19.Checked 291241984 30454533 offsets1_657) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q582915237 : Nat.primeCounting' 582915237 = 30478715 :=
  W854.LastRank19.point 215634 30476016 W854.LastRank19.boundary657 checked1_657.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q582915256 : Nat.primeCounting' 582915256 = 30478718 :=
  W854.LastRank19.point 215644 30476019 W854.LastRank19.boundary657 checked1_657.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def offsets1_658 : List (ℕ × ℕ) := [(170014,30497464),(170024,30497465)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def checked1_658 : PLift (W854.LastRank19.Checked 291504128 30480639 offsets1_658) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q583348285 : Nat.primeCounting' 583348285 = 30500163 :=
  W854.LastRank19.point 170014 30497464 W854.LastRank19.boundary658 checked1_658.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q583348304 : Nat.primeCounting' 583348304 = 30500164 :=
  W854.LastRank19.point 170024 30497465 W854.LastRank19.boundary658 checked1_658.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def offsets1_659 : List (ℕ × ℕ) := [(111607,30517765),(111617,30517767)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def checked1_659 : PLift (W854.LastRank19.Checked 291766272 30506711 offsets1_659) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q583755759 : Nat.primeCounting' 583755759 = 30520464 :=
  W854.LastRank19.point 111607 30517765 W854.LastRank19.boundary659 checked1_659.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q583755778 : Nat.primeCounting' 583755778 = 30520466 :=
  W854.LastRank19.point 111617 30517767 W854.LastRank19.boundary659 checked1_659.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def offsets1_660 : List (ℕ × ℕ) := [(42323,30536761),(42332,30536763),(222794,30554605),(222804,30554607)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def checked1_660 : PLift (W854.LastRank19.Checked 292028416 30532631 offsets1_660) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q584141478 : Nat.primeCounting' 584141478 = 30539460 :=
  W854.LastRank19.point 42323 30536761 W854.LastRank19.boundary660 checked1_660.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q584141497 : Nat.primeCounting' 584141497 = 30539462 :=
  W854.LastRank19.point 42332 30536763 W854.LastRank19.boundary660 checked1_660.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q584502421 : Nat.primeCounting' 584502421 = 30557304 :=
  W854.LastRank19.point 222794 30554605 W854.LastRank19.boundary660 checked1_660.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q584502440 : Nat.primeCounting' 584502440 = 30557306 :=
  W854.LastRank19.point 222804 30554607 W854.LastRank19.boundary660 checked1_660.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def offsets1_661 : List (ℕ × ℕ) := [(130159,30571387),(130168,30571388)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def checked1_661 : PLift (W854.LastRank19.Checked 292290560 30558459 offsets1_661) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q584841438 : Nat.primeCounting' 584841438 = 30574086 :=
  W854.LastRank19.point 130159 30571387 W854.LastRank19.boundary661 checked1_661.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q584841457 : Nat.primeCounting' 584841457 = 30574087 :=
  W854.LastRank19.point 130168 30571388 W854.LastRank19.boundary661 checked1_661.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def offsets1_662 : List (ℕ × ℕ) := [(27444,30587102),(27453,30587103),(176736,30601917),(176746,30601919)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def checked1_662 : PLift (W854.LastRank19.Checked 292552704 30584422 offsets1_662) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q585160296 : Nat.primeCounting' 585160296 = 30589801 :=
  W854.LastRank19.point 27444 30587102 W854.LastRank19.boundary662 checked1_662.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q585160315 : Nat.primeCounting' 585160315 = 30589802 :=
  W854.LastRank19.point 27453 30587103 W854.LastRank19.boundary662 checked1_662.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q585458881 : Nat.primeCounting' 585458881 = 30604616 :=
  W854.LastRank19.point 176736 30601917 W854.LastRank19.boundary662 checked1_662.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q585458900 : Nat.primeCounting' 585458900 = 30604618 :=
  W854.LastRank19.point 176746 30601919 W854.LastRank19.boundary662 checked1_662.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def offsets1_663 : List (ℕ × ℕ) := [(55335,30615917),(55344,30615919),(188335,30628990),(188344,30628991)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def checked1_663 : PLift (W854.LastRank19.Checked 292814848 30610435 offsets1_663) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q585740366 : Nat.primeCounting' 585740366 = 30618616 :=
  W854.LastRank19.point 55335 30615917 W854.LastRank19.boundary663 checked1_663.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q585740385 : Nat.primeCounting' 585740385 = 30618618 :=
  W854.LastRank19.point 55344 30615919 W854.LastRank19.boundary663 checked1_663.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q586006366 : Nat.primeCounting' 586006366 = 30631689 :=
  W854.LastRank19.point 188335 30628990 W854.LastRank19.boundary663 checked1_663.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q586006385 : Nat.primeCounting' 586006385 = 30631690 :=
  W854.LastRank19.point 188344 30628991 W854.LastRank19.boundary663 checked1_663.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def offsets1_664 : List (ℕ × ℕ) := [(50384,30641264),(50394,30641265),(166987,30652796),(166997,30652799)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def checked1_664 : PLift (W854.LastRank19.Checked 293076992 30636199 offsets1_664) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q586254753 : Nat.primeCounting' 586254753 = 30643963 :=
  W854.LastRank19.point 50384 30641264 W854.LastRank19.boundary664 checked1_664.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q586254772 : Nat.primeCounting' 586254772 = 30643964 :=
  W854.LastRank19.point 50394 30641265 W854.LastRank19.boundary664 checked1_664.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q586487959 : Nat.primeCounting' 586487959 = 30655495 :=
  W854.LastRank19.point 166987 30652796 W854.LastRank19.boundary664 checked1_664.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q586487978 : Nat.primeCounting' 586487978 = 30655498 :=
  W854.LastRank19.point 166997 30652799 W854.LastRank19.boundary664 checked1_664.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def offsets1_665 : List (ℕ × ℕ) := [(14397,30663738),(14407,30663740),(118346,30674019),(118356,30674021),(216025,30683656),(216035,30683658)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def checked1_665 : PLift (W854.LastRank19.Checked 293339136 30662321 offsets1_665) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q586707067 : Nat.primeCounting' 586707067 = 30666437 :=
  W854.LastRank19.point 14397 30663738 W854.LastRank19.boundary665 checked1_665.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q586707086 : Nat.primeCounting' 586707086 = 30666439 :=
  W854.LastRank19.point 14407 30663740 W854.LastRank19.boundary665 checked1_665.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q586914965 : Nat.primeCounting' 586914965 = 30676718 :=
  W854.LastRank19.point 118346 30674019 W854.LastRank19.boundary665 checked1_665.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q586914984 : Nat.primeCounting' 586914984 = 30676720 :=
  W854.LastRank19.point 118356 30674021 W854.LastRank19.boundary665 checked1_665.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q587110323 : Nat.primeCounting' 587110323 = 30686355 :=
  W854.LastRank19.point 216025 30683656 W854.LastRank19.boundary665 checked1_665.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q587110342 : Nat.primeCounting' 587110342 = 30686357 :=
  W854.LastRank19.point 216035 30683658 W854.LastRank19.boundary665 checked1_665.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def offsets1_666 : List (ℕ × ℕ) := [(45433,30692661),(45442,30692662),(130971,30701184),(130980,30701186),(211939,30709234),(211949,30709236)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def checked1_666 : PLift (W854.LastRank19.Checked 293601280 30688210 offsets1_666) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q587293426 : Nat.primeCounting' 587293426 = 30695360 :=
  W854.LastRank19.point 45433 30692661 W854.LastRank19.boundary666 checked1_666.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q587293445 : Nat.primeCounting' 587293445 = 30695361 :=
  W854.LastRank19.point 45442 30692662 W854.LastRank19.boundary666 checked1_666.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q587464502 : Nat.primeCounting' 587464502 = 30703883 :=
  W854.LastRank19.point 130971 30701184 W854.LastRank19.boundary666 checked1_666.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q587464521 : Nat.primeCounting' 587464521 = 30703885 :=
  W854.LastRank19.point 130980 30701186 W854.LastRank19.boundary666 checked1_666.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q587626439 : Nat.primeCounting' 587626439 = 30711933 :=
  W854.LastRank19.point 211939 30709234 W854.LastRank19.boundary666 checked1_666.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q587626458 : Nat.primeCounting' 587626458 = 30711935 :=
  W854.LastRank19.point 211949 30709236 W854.LastRank19.boundary666 checked1_666.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def offsets1_667 : List (ℕ × ℕ) := [(26280,30716795),(26289,30716796),(98100,30723903),(98109,30723904),(165626,30730506),(165635,30730508),(228354,30736697),(228364,30736698)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def checked1_667 : PLift (W854.LastRank19.Checked 293863424 30714176 offsets1_667) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q587779408 : Nat.primeCounting' 587779408 = 30719494 :=
  W854.LastRank19.point 26280 30716795 W854.LastRank19.boundary667 checked1_667.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q587779427 : Nat.primeCounting' 587779427 = 30719495 :=
  W854.LastRank19.point 26289 30716796 W854.LastRank19.boundary667 checked1_667.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q587923048 : Nat.primeCounting' 587923048 = 30726602 :=
  W854.LastRank19.point 98100 30723903 W854.LastRank19.boundary667 checked1_667.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q587923067 : Nat.primeCounting' 587923067 = 30726603 :=
  W854.LastRank19.point 98109 30723904 W854.LastRank19.boundary667 checked1_667.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q588058100 : Nat.primeCounting' 588058100 = 30733205 :=
  W854.LastRank19.point 165626 30730506 W854.LastRank19.boundary667 checked1_667.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q588058119 : Nat.primeCounting' 588058119 = 30733207 :=
  W854.LastRank19.point 165635 30730508 W854.LastRank19.boundary667 checked1_667.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q588183557 : Nat.primeCounting' 588183557 = 30739396 :=
  W854.LastRank19.point 228354 30736697 W854.LastRank19.boundary667 checked1_667.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q588183576 : Nat.primeCounting' 588183576 = 30739397 :=
  W854.LastRank19.point 228364 30736698 W854.LastRank19.boundary667 checked1_667.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def offsets1_668 : List (ℕ × ℕ) := [(25025,30742540),(25034,30742541),(80533,30748028),(80543,30748030),(132679,30753185),(132688,30753186),(181661,30757967),(181670,30757968),(227090,30762406),(227099,30762409)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def checked1_668 : PLift (W854.LastRank19.Checked 294125568 30739969 offsets1_668) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q588301186 : Nat.primeCounting' 588301186 = 30745239 :=
  W854.LastRank19.point 25025 30742540 W854.LastRank19.boundary668 checked1_668.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q588301205 : Nat.primeCounting' 588301205 = 30745240 :=
  W854.LastRank19.point 25034 30742541 W854.LastRank19.boundary668 checked1_668.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q588412203 : Nat.primeCounting' 588412203 = 30750727 :=
  W854.LastRank19.point 80533 30748028 W854.LastRank19.boundary668 checked1_668.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q588412222 : Nat.primeCounting' 588412222 = 30750729 :=
  W854.LastRank19.point 80543 30748030 W854.LastRank19.boundary668 checked1_668.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q588516494 : Nat.primeCounting' 588516494 = 30755884 :=
  W854.LastRank19.point 132679 30753185 W854.LastRank19.boundary668 checked1_668.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q588516513 : Nat.primeCounting' 588516513 = 30755885 :=
  W854.LastRank19.point 132688 30753186 W854.LastRank19.boundary668 checked1_668.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q588614458 : Nat.primeCounting' 588614458 = 30760666 :=
  W854.LastRank19.point 181661 30757967 W854.LastRank19.boundary668 checked1_668.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q588614477 : Nat.primeCounting' 588614477 = 30760667 :=
  W854.LastRank19.point 181670 30757968 W854.LastRank19.boundary668 checked1_668.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q588705316 : Nat.primeCounting' 588705316 = 30765105 :=
  W854.LastRank19.point 227090 30762406 W854.LastRank19.boundary668 checked1_668.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q588705335 : Nat.primeCounting' 588705335 = 30765108 :=
  W854.LastRank19.point 227099 30762409 W854.LastRank19.boundary668 checked1_668.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def offsets1_669 : List (ℕ × ℕ) := [(7116,30766596),(7126,30766597),(46921,30770564),(46931,30770566),(84627,30774337),(84636,30774339),(120461,30777969),(120470,30777971),(154965,30781356),(154974,30781358),(187151,30784558),(187160,30784559),(217560,30787644),(217570,30787646),(246887,30790542),(246896,30790543)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def checked1_669 : PLift (W854.LastRank19.Checked 294387712 30765890 offsets1_669) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q588789657 : Nat.primeCounting' 588789657 = 30769295 :=
  W854.LastRank19.point 7116 30766596 W854.LastRank19.boundary669 checked1_669.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q588789676 : Nat.primeCounting' 588789676 = 30769296 :=
  W854.LastRank19.point 7126 30766597 W854.LastRank19.boundary669 checked1_669.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q588869267 : Nat.primeCounting' 588869267 = 30773263 :=
  W854.LastRank19.point 46921 30770564 W854.LastRank19.boundary669 checked1_669.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q588869286 : Nat.primeCounting' 588869286 = 30773265 :=
  W854.LastRank19.point 46931 30770566 W854.LastRank19.boundary669 checked1_669.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q588944678 : Nat.primeCounting' 588944678 = 30777036 :=
  W854.LastRank19.point 84627 30774337 W854.LastRank19.boundary669 checked1_669.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q588944697 : Nat.primeCounting' 588944697 = 30777038 :=
  W854.LastRank19.point 84636 30774339 W854.LastRank19.boundary669 checked1_669.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q589016346 : Nat.primeCounting' 589016346 = 30780668 :=
  W854.LastRank19.point 120461 30777969 W854.LastRank19.boundary669 checked1_669.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q589016365 : Nat.primeCounting' 589016365 = 30780670 :=
  W854.LastRank19.point 120470 30777971 W854.LastRank19.boundary669 checked1_669.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q589085354 : Nat.primeCounting' 589085354 = 30784055 :=
  W854.LastRank19.point 154965 30781356 W854.LastRank19.boundary669 checked1_669.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q589085373 : Nat.primeCounting' 589085373 = 30784057 :=
  W854.LastRank19.point 154974 30781358 W854.LastRank19.boundary669 checked1_669.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q589149726 : Nat.primeCounting' 589149726 = 30787257 :=
  W854.LastRank19.point 187151 30784558 W854.LastRank19.boundary669 checked1_669.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q589149745 : Nat.primeCounting' 589149745 = 30787258 :=
  W854.LastRank19.point 187160 30784559 W854.LastRank19.boundary669 checked1_669.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q589210545 : Nat.primeCounting' 589210545 = 30790343 :=
  W854.LastRank19.point 217560 30787644 W854.LastRank19.boundary669 checked1_669.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q589210564 : Nat.primeCounting' 589210564 = 30790345 :=
  W854.LastRank19.point 217570 30787646 W854.LastRank19.boundary669 checked1_669.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q589269198 : Nat.primeCounting' 589269198 = 30793241 :=
  W854.LastRank19.point 246887 30790542 W854.LastRank19.boundary669 checked1_669.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q589269217 : Nat.primeCounting' 589269217 = 30793242 :=
  W854.LastRank19.point 246896 30790543 W854.LastRank19.boundary669 checked1_669.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def offsets1_670 : List (ℕ × ℕ) := [(12264,30793287),(12274,30793291),(38342,30795829),(38351,30795831),(62491,30798249),(62500,30798250),(85481,30800534),(85490,30800536),(107188,30802673),(107198,30802675),(127509,30804676),(127518,30804677),(146537,30806576),(146547,30806577),(164587,30808328),(164597,30808330),(181231,30809996),(181241,30809997),(197077,30811574),(197087,30811577),(212087,30813066),(212097,30813068),(226252,30814466),(226261,30814467),(239542,30815786),(239552,30815787),(252082,30817025),(252092,30817026)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def checked1_670 : PLift (W854.LastRank19.Checked 294649856 30792023 offsets1_670) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q589324241 : Nat.primeCounting' 589324241 = 30795986 :=
  W854.LastRank19.point 12264 30793287 W854.LastRank19.boundary670 checked1_670.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q589324260 : Nat.primeCounting' 589324260 = 30795990 :=
  W854.LastRank19.point 12274 30793291 W854.LastRank19.boundary670 checked1_670.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q589376396 : Nat.primeCounting' 589376396 = 30798528 :=
  W854.LastRank19.point 38342 30795829 W854.LastRank19.boundary670 checked1_670.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q589376415 : Nat.primeCounting' 589376415 = 30798530 :=
  W854.LastRank19.point 38351 30795831 W854.LastRank19.boundary670 checked1_670.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q589424694 : Nat.primeCounting' 589424694 = 30800948 :=
  W854.LastRank19.point 62491 30798249 W854.LastRank19.boundary670 checked1_670.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q589424713 : Nat.primeCounting' 589424713 = 30800949 :=
  W854.LastRank19.point 62500 30798250 W854.LastRank19.boundary670 checked1_670.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q589470674 : Nat.primeCounting' 589470674 = 30803233 :=
  W854.LastRank19.point 85481 30800534 W854.LastRank19.boundary670 checked1_670.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q589470693 : Nat.primeCounting' 589470693 = 30803235 :=
  W854.LastRank19.point 85490 30800536 W854.LastRank19.boundary670 checked1_670.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q589514089 : Nat.primeCounting' 589514089 = 30805372 :=
  W854.LastRank19.point 107188 30802673 W854.LastRank19.boundary670 checked1_670.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q589514108 : Nat.primeCounting' 589514108 = 30805374 :=
  W854.LastRank19.point 107198 30802675 W854.LastRank19.boundary670 checked1_670.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q589554730 : Nat.primeCounting' 589554730 = 30807375 :=
  W854.LastRank19.point 127509 30804676 W854.LastRank19.boundary670 checked1_670.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q589554749 : Nat.primeCounting' 589554749 = 30807376 :=
  W854.LastRank19.point 127518 30804677 W854.LastRank19.boundary670 checked1_670.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q589592787 : Nat.primeCounting' 589592787 = 30809275 :=
  W854.LastRank19.point 146537 30806576 W854.LastRank19.boundary670 checked1_670.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q589592806 : Nat.primeCounting' 589592806 = 30809276 :=
  W854.LastRank19.point 146547 30806577 W854.LastRank19.boundary670 checked1_670.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q589628887 : Nat.primeCounting' 589628887 = 30811027 :=
  W854.LastRank19.point 164587 30808328 W854.LastRank19.boundary670 checked1_670.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q589628906 : Nat.primeCounting' 589628906 = 30811029 :=
  W854.LastRank19.point 164597 30808330 W854.LastRank19.boundary670 checked1_670.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q589662175 : Nat.primeCounting' 589662175 = 30812695 :=
  W854.LastRank19.point 181231 30809996 W854.LastRank19.boundary670 checked1_670.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q589662194 : Nat.primeCounting' 589662194 = 30812696 :=
  W854.LastRank19.point 181241 30809997 W854.LastRank19.boundary670 checked1_670.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q589693867 : Nat.primeCounting' 589693867 = 30814273 :=
  W854.LastRank19.point 197077 30811574 W854.LastRank19.boundary670 checked1_670.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q589693886 : Nat.primeCounting' 589693886 = 30814276 :=
  W854.LastRank19.point 197087 30811577 W854.LastRank19.boundary670 checked1_670.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q589723887 : Nat.primeCounting' 589723887 = 30815765 :=
  W854.LastRank19.point 212087 30813066 W854.LastRank19.boundary670 checked1_670.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q589723906 : Nat.primeCounting' 589723906 = 30815767 :=
  W854.LastRank19.point 212097 30813068 W854.LastRank19.boundary670 checked1_670.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q589752216 : Nat.primeCounting' 589752216 = 30817165 :=
  W854.LastRank19.point 226252 30814466 W854.LastRank19.boundary670 checked1_670.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q589752235 : Nat.primeCounting' 589752235 = 30817166 :=
  W854.LastRank19.point 226261 30814467 W854.LastRank19.boundary670 checked1_670.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q589778797 : Nat.primeCounting' 589778797 = 30818485 :=
  W854.LastRank19.point 239542 30815786 W854.LastRank19.boundary670 checked1_670.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q589778816 : Nat.primeCounting' 589778816 = 30818486 :=
  W854.LastRank19.point 239552 30815787 W854.LastRank19.boundary670 checked1_670.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q589803877 : Nat.primeCounting' 589803877 = 30819724 :=
  W854.LastRank19.point 252082 30817025 W854.LastRank19.boundary670 checked1_670.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q589803896 : Nat.primeCounting' 589803896 = 30819725 :=
  W854.LastRank19.point 252092 30817026 W854.LastRank19.boundary670 checked1_670.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def offsets1_671 : List (ℕ × ℕ) := [(1709,30818229),(1718,30818230),(13147,30819375),(13156,30819376),(24034,30820482),(24043,30820484),(34560,30821524),(34569,30821525),(44449,30822505),(44459,30822507),(53778,30823432),(53788,30823434),(62585,30824311),(62594,30824312),(70926,30825121),(70935,30825124),(78621,30825906),(78630,30825908),(86078,30826653),(86088,30826654),(93175,30827374),(93184,30827376),(100024,30828032),(100034,30828035),(106294,30828659),(106304,30828662),(112241,30829226),(112251,30829227),(117618,30829777),(117628,30829778),(122853,30830296),(122862,30830298),(127793,30830785),(127802,30830787),(132438,30831247),(132448,30831249),(136818,30831691),(136827,30831692),(141036,30832077),(141045,30832080),(144712,30832436),(144722,30832438),(148113,30832797),(148123,30832799),(151552,30833119),(151562,30833121),(154602,30833423),(154611,30833425),(157490,30833715),(157499,30833717),(160264,30833990),(160273,30833992),(162876,30834232),(162886,30834234),(165175,30834465),(165185,30834467),(167398,30834688),(167408,30834689),(169507,30834906),(169517,30834909),(171578,30835117),(171588,30835119),(173592,30835313),(173602,30835314),(175445,30835506),(175454,30835508),(177288,30835681),(177297,30835682),(178941,30835838),(178950,30835840),(180442,30835990),(180451,30835991),(181876,30836131),(181886,30836133),(183225,30836270),(183235,30836272),(184536,30836397),(184546,30836399),(185743,30836514),(185752,30836515),(186854,30836616),(186864,30836619),(187842,30836708),(187852,30836710),(188697,30836802),(188707,30836803),(189590,30836894),(189600,30836897),(190474,30836984),(190483,30836985),(191319,30837076),(191329,30837077),(192193,30837164),(192203,30837167),(193029,30837253),(193039,30837254),(193875,30837339),(193884,30837341),(194692,30837416),(194701,30837417),(195423,30837490),(195433,30837492),(196136,30837570),(196145,30837571),(196886,30837645),(196896,30837648),(197608,30837720),(197618,30837722),(198321,30837791),(198330,30837793),(198986,30837849),(198995,30837850),(199537,30837910),(199546,30837913),(200135,30837962),(200145,30837963),(200610,30838007),(200620,30838008),(201038,30838049),(201047,30838051),(201437,30838094),(201446,30838097),(201883,30838135),(201893,30838136),(202254,30838170),(202263,30838171),(202586,30838203),(202596,30838204),(202900,30838232),(202909,30838234),(203175,30838255),(203185,30838259),(203394,30838278),(203403,30838280),(203612,30838300),(203622,30838303),(203821,30838319),(203831,30838321),(204011,30838342),(204021,30838343),(204220,30838361),(204230,30838363),(204410,30838376),(204420,30838380),(204562,30838393),(204572,30838395),(204714,30838409),(204724,30838411),(204866,30838426),(204876,30838428),(205018,30838441),(205028,30838442),(205161,30838456),(205170,30838457),(205303,30838472),(205313,30838473),(205455,30838486),(205465,30838490),(205588,30838503),(205598,30838506),(205750,30838522),(205759,30838524),(205940,30838536),(205949,30838538),(206073,30838546),(206082,30838548),(206158,30838553),(206168,30838554),(206225,30838559),(206234,30838561),(206282,30838567),(206291,30838568),(206358,30838580),(206367,30838581),(206481,30838589),(206491,30838591),(206576,30838598),(206586,30838599),(206652,30838602),(206662,30838604),(206690,30838605),(206700,30838607),(206719,30838608),(206728,30838610),(206747,30838610),(206757,30838611),(206776,30838611)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def checked1_671 : PLift (W854.LastRank19.Checked 294912000 30818062 offsets1_671) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q589827418 : Nat.primeCounting' 589827418 = 30820928 :=
  W854.LastRank19.point 1709 30818229 W854.LastRank19.boundary671 checked1_671.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q589827437 : Nat.primeCounting' 589827437 = 30820929 :=
  W854.LastRank19.point 1718 30818230 W854.LastRank19.boundary671 checked1_671.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q589850294 : Nat.primeCounting' 589850294 = 30822074 :=
  W854.LastRank19.point 13147 30819375 W854.LastRank19.boundary671 checked1_671.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q589850313 : Nat.primeCounting' 589850313 = 30822075 :=
  W854.LastRank19.point 13156 30819376 W854.LastRank19.boundary671 checked1_671.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q589872068 : Nat.primeCounting' 589872068 = 30823181 :=
  W854.LastRank19.point 24034 30820482 W854.LastRank19.boundary671 checked1_671.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q589872087 : Nat.primeCounting' 589872087 = 30823183 :=
  W854.LastRank19.point 24043 30820484 W854.LastRank19.boundary671 checked1_671.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q589893120 : Nat.primeCounting' 589893120 = 30824223 :=
  W854.LastRank19.point 34560 30821524 W854.LastRank19.boundary671 checked1_671.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q589893139 : Nat.primeCounting' 589893139 = 30824224 :=
  W854.LastRank19.point 34569 30821525 W854.LastRank19.boundary671 checked1_671.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q589912899 : Nat.primeCounting' 589912899 = 30825204 :=
  W854.LastRank19.point 44449 30822505 W854.LastRank19.boundary671 checked1_671.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q589912918 : Nat.primeCounting' 589912918 = 30825206 :=
  W854.LastRank19.point 44459 30822507 W854.LastRank19.boundary671 checked1_671.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q589931557 : Nat.primeCounting' 589931557 = 30826131 :=
  W854.LastRank19.point 53778 30823432 W854.LastRank19.boundary671 checked1_671.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q589931576 : Nat.primeCounting' 589931576 = 30826133 :=
  W854.LastRank19.point 53788 30823434 W854.LastRank19.boundary671 checked1_671.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q589949170 : Nat.primeCounting' 589949170 = 30827010 :=
  W854.LastRank19.point 62585 30824311 W854.LastRank19.boundary671 checked1_671.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q589949189 : Nat.primeCounting' 589949189 = 30827011 :=
  W854.LastRank19.point 62594 30824312 W854.LastRank19.boundary671 checked1_671.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q589965852 : Nat.primeCounting' 589965852 = 30827820 :=
  W854.LastRank19.point 70926 30825121 W854.LastRank19.boundary671 checked1_671.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q589965871 : Nat.primeCounting' 589965871 = 30827823 :=
  W854.LastRank19.point 70935 30825124 W854.LastRank19.boundary671 checked1_671.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q589981242 : Nat.primeCounting' 589981242 = 30828605 :=
  W854.LastRank19.point 78621 30825906 W854.LastRank19.boundary671 checked1_671.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q589981261 : Nat.primeCounting' 589981261 = 30828607 :=
  W854.LastRank19.point 78630 30825908 W854.LastRank19.boundary671 checked1_671.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q589996157 : Nat.primeCounting' 589996157 = 30829352 :=
  W854.LastRank19.point 86078 30826653 W854.LastRank19.boundary671 checked1_671.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q589996176 : Nat.primeCounting' 589996176 = 30829353 :=
  W854.LastRank19.point 86088 30826654 W854.LastRank19.boundary671 checked1_671.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q590010350 : Nat.primeCounting' 590010350 = 30830073 :=
  W854.LastRank19.point 93175 30827374 W854.LastRank19.boundary671 checked1_671.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q590010369 : Nat.primeCounting' 590010369 = 30830075 :=
  W854.LastRank19.point 93184 30827376 W854.LastRank19.boundary671 checked1_671.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q590024049 : Nat.primeCounting' 590024049 = 30830731 :=
  W854.LastRank19.point 100024 30828032 W854.LastRank19.boundary671 checked1_671.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q590024068 : Nat.primeCounting' 590024068 = 30830734 :=
  W854.LastRank19.point 100034 30828035 W854.LastRank19.boundary671 checked1_671.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q590036589 : Nat.primeCounting' 590036589 = 30831358 :=
  W854.LastRank19.point 106294 30828659 W854.LastRank19.boundary671 checked1_671.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q590036608 : Nat.primeCounting' 590036608 = 30831361 :=
  W854.LastRank19.point 106304 30828662 W854.LastRank19.boundary671 checked1_671.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q590048483 : Nat.primeCounting' 590048483 = 30831925 :=
  W854.LastRank19.point 112241 30829226 W854.LastRank19.boundary671 checked1_671.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q590048502 : Nat.primeCounting' 590048502 = 30831926 :=
  W854.LastRank19.point 112251 30829227 W854.LastRank19.boundary671 checked1_671.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q590059237 : Nat.primeCounting' 590059237 = 30832476 :=
  W854.LastRank19.point 117618 30829777 W854.LastRank19.boundary671 checked1_671.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q590059256 : Nat.primeCounting' 590059256 = 30832477 :=
  W854.LastRank19.point 117628 30829778 W854.LastRank19.boundary671 checked1_671.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q590069706 : Nat.primeCounting' 590069706 = 30832995 :=
  W854.LastRank19.point 122853 30830296 W854.LastRank19.boundary671 checked1_671.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q590069725 : Nat.primeCounting' 590069725 = 30832997 :=
  W854.LastRank19.point 122862 30830298 W854.LastRank19.boundary671 checked1_671.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q590079586 : Nat.primeCounting' 590079586 = 30833484 :=
  W854.LastRank19.point 127793 30830785 W854.LastRank19.boundary671 checked1_671.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q590079605 : Nat.primeCounting' 590079605 = 30833486 :=
  W854.LastRank19.point 127802 30830787 W854.LastRank19.boundary671 checked1_671.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q590088877 : Nat.primeCounting' 590088877 = 30833946 :=
  W854.LastRank19.point 132438 30831247 W854.LastRank19.boundary671 checked1_671.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q590088896 : Nat.primeCounting' 590088896 = 30833948 :=
  W854.LastRank19.point 132448 30831249 W854.LastRank19.boundary671 checked1_671.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q590097636 : Nat.primeCounting' 590097636 = 30834390 :=
  W854.LastRank19.point 136818 30831691 W854.LastRank19.boundary671 checked1_671.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q590097655 : Nat.primeCounting' 590097655 = 30834391 :=
  W854.LastRank19.point 136827 30831692 W854.LastRank19.boundary671 checked1_671.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q590106072 : Nat.primeCounting' 590106072 = 30834776 :=
  W854.LastRank19.point 141036 30832077 W854.LastRank19.boundary671 checked1_671.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q590106091 : Nat.primeCounting' 590106091 = 30834779 :=
  W854.LastRank19.point 141045 30832080 W854.LastRank19.boundary671 checked1_671.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q590113425 : Nat.primeCounting' 590113425 = 30835135 :=
  W854.LastRank19.point 144712 30832436 W854.LastRank19.boundary671 checked1_671.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q590113444 : Nat.primeCounting' 590113444 = 30835137 :=
  W854.LastRank19.point 144722 30832438 W854.LastRank19.boundary671 checked1_671.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q590120227 : Nat.primeCounting' 590120227 = 30835496 :=
  W854.LastRank19.point 148113 30832797 W854.LastRank19.boundary671 checked1_671.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q590120246 : Nat.primeCounting' 590120246 = 30835498 :=
  W854.LastRank19.point 148123 30832799 W854.LastRank19.boundary671 checked1_671.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q590127105 : Nat.primeCounting' 590127105 = 30835818 :=
  W854.LastRank19.point 151552 30833119 W854.LastRank19.boundary671 checked1_671.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q590127124 : Nat.primeCounting' 590127124 = 30835820 :=
  W854.LastRank19.point 151562 30833121 W854.LastRank19.boundary671 checked1_671.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q590133204 : Nat.primeCounting' 590133204 = 30836122 :=
  W854.LastRank19.point 154602 30833423 W854.LastRank19.boundary671 checked1_671.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q590133223 : Nat.primeCounting' 590133223 = 30836124 :=
  W854.LastRank19.point 154611 30833425 W854.LastRank19.boundary671 checked1_671.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q590138980 : Nat.primeCounting' 590138980 = 30836414 :=
  W854.LastRank19.point 157490 30833715 W854.LastRank19.boundary671 checked1_671.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q590138999 : Nat.primeCounting' 590138999 = 30836416 :=
  W854.LastRank19.point 157499 30833717 W854.LastRank19.boundary671 checked1_671.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q590144528 : Nat.primeCounting' 590144528 = 30836689 :=
  W854.LastRank19.point 160264 30833990 W854.LastRank19.boundary671 checked1_671.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q590144547 : Nat.primeCounting' 590144547 = 30836691 :=
  W854.LastRank19.point 160273 30833992 W854.LastRank19.boundary671 checked1_671.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q590149753 : Nat.primeCounting' 590149753 = 30836931 :=
  W854.LastRank19.point 162876 30834232 W854.LastRank19.boundary671 checked1_671.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q590149772 : Nat.primeCounting' 590149772 = 30836933 :=
  W854.LastRank19.point 162886 30834234 W854.LastRank19.boundary671 checked1_671.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q590154351 : Nat.primeCounting' 590154351 = 30837164 :=
  W854.LastRank19.point 165175 30834465 W854.LastRank19.boundary671 checked1_671.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q590154370 : Nat.primeCounting' 590154370 = 30837166 :=
  W854.LastRank19.point 165185 30834467 W854.LastRank19.boundary671 checked1_671.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q590158797 : Nat.primeCounting' 590158797 = 30837387 :=
  W854.LastRank19.point 167398 30834688 W854.LastRank19.boundary671 checked1_671.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q590158816 : Nat.primeCounting' 590158816 = 30837388 :=
  W854.LastRank19.point 167408 30834689 W854.LastRank19.boundary671 checked1_671.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q590163015 : Nat.primeCounting' 590163015 = 30837605 :=
  W854.LastRank19.point 169507 30834906 W854.LastRank19.boundary671 checked1_671.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q590163034 : Nat.primeCounting' 590163034 = 30837608 :=
  W854.LastRank19.point 169517 30834909 W854.LastRank19.boundary671 checked1_671.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q590167157 : Nat.primeCounting' 590167157 = 30837816 :=
  W854.LastRank19.point 171578 30835117 W854.LastRank19.boundary671 checked1_671.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q590167176 : Nat.primeCounting' 590167176 = 30837818 :=
  W854.LastRank19.point 171588 30835119 W854.LastRank19.boundary671 checked1_671.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q590171185 : Nat.primeCounting' 590171185 = 30838012 :=
  W854.LastRank19.point 173592 30835313 W854.LastRank19.boundary671 checked1_671.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q590171204 : Nat.primeCounting' 590171204 = 30838013 :=
  W854.LastRank19.point 173602 30835314 W854.LastRank19.boundary671 checked1_671.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q590174890 : Nat.primeCounting' 590174890 = 30838205 :=
  W854.LastRank19.point 175445 30835506 W854.LastRank19.boundary671 checked1_671.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q590174909 : Nat.primeCounting' 590174909 = 30838207 :=
  W854.LastRank19.point 175454 30835508 W854.LastRank19.boundary671 checked1_671.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q590178576 : Nat.primeCounting' 590178576 = 30838380 :=
  W854.LastRank19.point 177288 30835681 W854.LastRank19.boundary671 checked1_671.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q590178595 : Nat.primeCounting' 590178595 = 30838381 :=
  W854.LastRank19.point 177297 30835682 W854.LastRank19.boundary671 checked1_671.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q590181882 : Nat.primeCounting' 590181882 = 30838537 :=
  W854.LastRank19.point 178941 30835838 W854.LastRank19.boundary671 checked1_671.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q590181901 : Nat.primeCounting' 590181901 = 30838539 :=
  W854.LastRank19.point 178950 30835840 W854.LastRank19.boundary671 checked1_671.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q590184884 : Nat.primeCounting' 590184884 = 30838689 :=
  W854.LastRank19.point 180442 30835990 W854.LastRank19.boundary671 checked1_671.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q590184903 : Nat.primeCounting' 590184903 = 30838690 :=
  W854.LastRank19.point 180451 30835991 W854.LastRank19.boundary671 checked1_671.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q590187753 : Nat.primeCounting' 590187753 = 30838830 :=
  W854.LastRank19.point 181876 30836131 W854.LastRank19.boundary671 checked1_671.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q590187772 : Nat.primeCounting' 590187772 = 30838832 :=
  W854.LastRank19.point 181886 30836133 W854.LastRank19.boundary671 checked1_671.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q590190451 : Nat.primeCounting' 590190451 = 30838969 :=
  W854.LastRank19.point 183225 30836270 W854.LastRank19.boundary671 checked1_671.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q590190470 : Nat.primeCounting' 590190470 = 30838971 :=
  W854.LastRank19.point 183235 30836272 W854.LastRank19.boundary671 checked1_671.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q590193073 : Nat.primeCounting' 590193073 = 30839096 :=
  W854.LastRank19.point 184536 30836397 W854.LastRank19.boundary671 checked1_671.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q590193092 : Nat.primeCounting' 590193092 = 30839098 :=
  W854.LastRank19.point 184546 30836399 W854.LastRank19.boundary671 checked1_671.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q590195486 : Nat.primeCounting' 590195486 = 30839213 :=
  W854.LastRank19.point 185743 30836514 W854.LastRank19.boundary671 checked1_671.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q590195505 : Nat.primeCounting' 590195505 = 30839214 :=
  W854.LastRank19.point 185752 30836515 W854.LastRank19.boundary671 checked1_671.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q590197709 : Nat.primeCounting' 590197709 = 30839315 :=
  W854.LastRank19.point 186854 30836616 W854.LastRank19.boundary671 checked1_671.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q590197728 : Nat.primeCounting' 590197728 = 30839318 :=
  W854.LastRank19.point 186864 30836619 W854.LastRank19.boundary671 checked1_671.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q590199685 : Nat.primeCounting' 590199685 = 30839407 :=
  W854.LastRank19.point 187842 30836708 W854.LastRank19.boundary671 checked1_671.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q590199704 : Nat.primeCounting' 590199704 = 30839409 :=
  W854.LastRank19.point 187852 30836710 W854.LastRank19.boundary671 checked1_671.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q590201395 : Nat.primeCounting' 590201395 = 30839501 :=
  W854.LastRank19.point 188697 30836802 W854.LastRank19.boundary671 checked1_671.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q590201414 : Nat.primeCounting' 590201414 = 30839502 :=
  W854.LastRank19.point 188707 30836803 W854.LastRank19.boundary671 checked1_671.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q590203181 : Nat.primeCounting' 590203181 = 30839593 :=
  W854.LastRank19.point 189590 30836894 W854.LastRank19.boundary671 checked1_671.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q590203200 : Nat.primeCounting' 590203200 = 30839596 :=
  W854.LastRank19.point 189600 30836897 W854.LastRank19.boundary671 checked1_671.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q590204948 : Nat.primeCounting' 590204948 = 30839683 :=
  W854.LastRank19.point 190474 30836984 W854.LastRank19.boundary671 checked1_671.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q590204967 : Nat.primeCounting' 590204967 = 30839684 :=
  W854.LastRank19.point 190483 30836985 W854.LastRank19.boundary671 checked1_671.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q590206639 : Nat.primeCounting' 590206639 = 30839775 :=
  W854.LastRank19.point 191319 30837076 W854.LastRank19.boundary671 checked1_671.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q590206658 : Nat.primeCounting' 590206658 = 30839776 :=
  W854.LastRank19.point 191329 30837077 W854.LastRank19.boundary671 checked1_671.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q590208387 : Nat.primeCounting' 590208387 = 30839863 :=
  W854.LastRank19.point 192193 30837164 W854.LastRank19.boundary671 checked1_671.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q590208406 : Nat.primeCounting' 590208406 = 30839866 :=
  W854.LastRank19.point 192203 30837167 W854.LastRank19.boundary671 checked1_671.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q590210059 : Nat.primeCounting' 590210059 = 30839952 :=
  W854.LastRank19.point 193029 30837253 W854.LastRank19.boundary671 checked1_671.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q590210078 : Nat.primeCounting' 590210078 = 30839953 :=
  W854.LastRank19.point 193039 30837254 W854.LastRank19.boundary671 checked1_671.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q590211750 : Nat.primeCounting' 590211750 = 30840038 :=
  W854.LastRank19.point 193875 30837339 W854.LastRank19.boundary671 checked1_671.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q590211769 : Nat.primeCounting' 590211769 = 30840040 :=
  W854.LastRank19.point 193884 30837341 W854.LastRank19.boundary671 checked1_671.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q590213384 : Nat.primeCounting' 590213384 = 30840115 :=
  W854.LastRank19.point 194692 30837416 W854.LastRank19.boundary671 checked1_671.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q590213403 : Nat.primeCounting' 590213403 = 30840116 :=
  W854.LastRank19.point 194701 30837417 W854.LastRank19.boundary671 checked1_671.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q590214847 : Nat.primeCounting' 590214847 = 30840189 :=
  W854.LastRank19.point 195423 30837490 W854.LastRank19.boundary671 checked1_671.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q590214866 : Nat.primeCounting' 590214866 = 30840191 :=
  W854.LastRank19.point 195433 30837492 W854.LastRank19.boundary671 checked1_671.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q590216272 : Nat.primeCounting' 590216272 = 30840269 :=
  W854.LastRank19.point 196136 30837570 W854.LastRank19.boundary671 checked1_671.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q590216291 : Nat.primeCounting' 590216291 = 30840270 :=
  W854.LastRank19.point 196145 30837571 W854.LastRank19.boundary671 checked1_671.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q590217773 : Nat.primeCounting' 590217773 = 30840344 :=
  W854.LastRank19.point 196886 30837645 W854.LastRank19.boundary671 checked1_671.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q590217792 : Nat.primeCounting' 590217792 = 30840347 :=
  W854.LastRank19.point 196896 30837648 W854.LastRank19.boundary671 checked1_671.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q590219217 : Nat.primeCounting' 590219217 = 30840419 :=
  W854.LastRank19.point 197608 30837720 W854.LastRank19.boundary671 checked1_671.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q590219236 : Nat.primeCounting' 590219236 = 30840421 :=
  W854.LastRank19.point 197618 30837722 W854.LastRank19.boundary671 checked1_671.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q590220642 : Nat.primeCounting' 590220642 = 30840490 :=
  W854.LastRank19.point 198321 30837791 W854.LastRank19.boundary671 checked1_671.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q590220661 : Nat.primeCounting' 590220661 = 30840492 :=
  W854.LastRank19.point 198330 30837793 W854.LastRank19.boundary671 checked1_671.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q590221972 : Nat.primeCounting' 590221972 = 30840548 :=
  W854.LastRank19.point 198986 30837849 W854.LastRank19.boundary671 checked1_671.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q590221991 : Nat.primeCounting' 590221991 = 30840549 :=
  W854.LastRank19.point 198995 30837850 W854.LastRank19.boundary671 checked1_671.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q590223074 : Nat.primeCounting' 590223074 = 30840609 :=
  W854.LastRank19.point 199537 30837910 W854.LastRank19.boundary671 checked1_671.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q590223093 : Nat.primeCounting' 590223093 = 30840612 :=
  W854.LastRank19.point 199546 30837913 W854.LastRank19.boundary671 checked1_671.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q590224271 : Nat.primeCounting' 590224271 = 30840661 :=
  W854.LastRank19.point 200135 30837962 W854.LastRank19.boundary671 checked1_671.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q590224290 : Nat.primeCounting' 590224290 = 30840662 :=
  W854.LastRank19.point 200145 30837963 W854.LastRank19.boundary671 checked1_671.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q590225221 : Nat.primeCounting' 590225221 = 30840706 :=
  W854.LastRank19.point 200610 30838007 W854.LastRank19.boundary671 checked1_671.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q590225240 : Nat.primeCounting' 590225240 = 30840707 :=
  W854.LastRank19.point 200620 30838008 W854.LastRank19.boundary671 checked1_671.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q590226076 : Nat.primeCounting' 590226076 = 30840748 :=
  W854.LastRank19.point 201038 30838049 W854.LastRank19.boundary671 checked1_671.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q590226095 : Nat.primeCounting' 590226095 = 30840750 :=
  W854.LastRank19.point 201047 30838051 W854.LastRank19.boundary671 checked1_671.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q590226874 : Nat.primeCounting' 590226874 = 30840793 :=
  W854.LastRank19.point 201437 30838094 W854.LastRank19.boundary671 checked1_671.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q590226893 : Nat.primeCounting' 590226893 = 30840796 :=
  W854.LastRank19.point 201446 30838097 W854.LastRank19.boundary671 checked1_671.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q590227767 : Nat.primeCounting' 590227767 = 30840834 :=
  W854.LastRank19.point 201883 30838135 W854.LastRank19.boundary671 checked1_671.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q590227786 : Nat.primeCounting' 590227786 = 30840835 :=
  W854.LastRank19.point 201893 30838136 W854.LastRank19.boundary671 checked1_671.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q590228508 : Nat.primeCounting' 590228508 = 30840869 :=
  W854.LastRank19.point 202254 30838170 W854.LastRank19.boundary671 checked1_671.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q590228527 : Nat.primeCounting' 590228527 = 30840870 :=
  W854.LastRank19.point 202263 30838171 W854.LastRank19.boundary671 checked1_671.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q590229173 : Nat.primeCounting' 590229173 = 30840902 :=
  W854.LastRank19.point 202586 30838203 W854.LastRank19.boundary671 checked1_671.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q590229192 : Nat.primeCounting' 590229192 = 30840903 :=
  W854.LastRank19.point 202596 30838204 W854.LastRank19.boundary671 checked1_671.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q590229800 : Nat.primeCounting' 590229800 = 30840931 :=
  W854.LastRank19.point 202900 30838232 W854.LastRank19.boundary671 checked1_671.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q590229819 : Nat.primeCounting' 590229819 = 30840933 :=
  W854.LastRank19.point 202909 30838234 W854.LastRank19.boundary671 checked1_671.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q590230351 : Nat.primeCounting' 590230351 = 30840954 :=
  W854.LastRank19.point 203175 30838255 W854.LastRank19.boundary671 checked1_671.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q590230370 : Nat.primeCounting' 590230370 = 30840958 :=
  W854.LastRank19.point 203185 30838259 W854.LastRank19.boundary671 checked1_671.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q590230788 : Nat.primeCounting' 590230788 = 30840977 :=
  W854.LastRank19.point 203394 30838278 W854.LastRank19.boundary671 checked1_671.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q590230807 : Nat.primeCounting' 590230807 = 30840979 :=
  W854.LastRank19.point 203403 30838280 W854.LastRank19.boundary671 checked1_671.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q590231225 : Nat.primeCounting' 590231225 = 30840999 :=
  W854.LastRank19.point 203612 30838300 W854.LastRank19.boundary671 checked1_671.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q590231244 : Nat.primeCounting' 590231244 = 30841002 :=
  W854.LastRank19.point 203622 30838303 W854.LastRank19.boundary671 checked1_671.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q590231643 : Nat.primeCounting' 590231643 = 30841018 :=
  W854.LastRank19.point 203821 30838319 W854.LastRank19.boundary671 checked1_671.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q590231662 : Nat.primeCounting' 590231662 = 30841020 :=
  W854.LastRank19.point 203831 30838321 W854.LastRank19.boundary671 checked1_671.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q590232023 : Nat.primeCounting' 590232023 = 30841041 :=
  W854.LastRank19.point 204011 30838342 W854.LastRank19.boundary671 checked1_671.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q590232042 : Nat.primeCounting' 590232042 = 30841042 :=
  W854.LastRank19.point 204021 30838343 W854.LastRank19.boundary671 checked1_671.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q590232441 : Nat.primeCounting' 590232441 = 30841060 :=
  W854.LastRank19.point 204220 30838361 W854.LastRank19.boundary671 checked1_671.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q590232460 : Nat.primeCounting' 590232460 = 30841062 :=
  W854.LastRank19.point 204230 30838363 W854.LastRank19.boundary671 checked1_671.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q590232821 : Nat.primeCounting' 590232821 = 30841075 :=
  W854.LastRank19.point 204410 30838376 W854.LastRank19.boundary671 checked1_671.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q590232840 : Nat.primeCounting' 590232840 = 30841079 :=
  W854.LastRank19.point 204420 30838380 W854.LastRank19.boundary671 checked1_671.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q590233125 : Nat.primeCounting' 590233125 = 30841092 :=
  W854.LastRank19.point 204562 30838393 W854.LastRank19.boundary671 checked1_671.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q590233144 : Nat.primeCounting' 590233144 = 30841094 :=
  W854.LastRank19.point 204572 30838395 W854.LastRank19.boundary671 checked1_671.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q590233429 : Nat.primeCounting' 590233429 = 30841108 :=
  W854.LastRank19.point 204714 30838409 W854.LastRank19.boundary671 checked1_671.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q590233448 : Nat.primeCounting' 590233448 = 30841110 :=
  W854.LastRank19.point 204724 30838411 W854.LastRank19.boundary671 checked1_671.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q590233733 : Nat.primeCounting' 590233733 = 30841125 :=
  W854.LastRank19.point 204866 30838426 W854.LastRank19.boundary671 checked1_671.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q590233752 : Nat.primeCounting' 590233752 = 30841127 :=
  W854.LastRank19.point 204876 30838428 W854.LastRank19.boundary671 checked1_671.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q590234037 : Nat.primeCounting' 590234037 = 30841140 :=
  W854.LastRank19.point 205018 30838441 W854.LastRank19.boundary671 checked1_671.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q590234056 : Nat.primeCounting' 590234056 = 30841141 :=
  W854.LastRank19.point 205028 30838442 W854.LastRank19.boundary671 checked1_671.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q590234322 : Nat.primeCounting' 590234322 = 30841155 :=
  W854.LastRank19.point 205161 30838456 W854.LastRank19.boundary671 checked1_671.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q590234341 : Nat.primeCounting' 590234341 = 30841156 :=
  W854.LastRank19.point 205170 30838457 W854.LastRank19.boundary671 checked1_671.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q590234607 : Nat.primeCounting' 590234607 = 30841171 :=
  W854.LastRank19.point 205303 30838472 W854.LastRank19.boundary671 checked1_671.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q590234626 : Nat.primeCounting' 590234626 = 30841172 :=
  W854.LastRank19.point 205313 30838473 W854.LastRank19.boundary671 checked1_671.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q590234911 : Nat.primeCounting' 590234911 = 30841185 :=
  W854.LastRank19.point 205455 30838486 W854.LastRank19.boundary671 checked1_671.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q590234930 : Nat.primeCounting' 590234930 = 30841189 :=
  W854.LastRank19.point 205465 30838490 W854.LastRank19.boundary671 checked1_671.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q590235177 : Nat.primeCounting' 590235177 = 30841202 :=
  W854.LastRank19.point 205588 30838503 W854.LastRank19.boundary671 checked1_671.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q590235196 : Nat.primeCounting' 590235196 = 30841205 :=
  W854.LastRank19.point 205598 30838506 W854.LastRank19.boundary671 checked1_671.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q590235500 : Nat.primeCounting' 590235500 = 30841221 :=
  W854.LastRank19.point 205750 30838522 W854.LastRank19.boundary671 checked1_671.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q590235519 : Nat.primeCounting' 590235519 = 30841223 :=
  W854.LastRank19.point 205759 30838524 W854.LastRank19.boundary671 checked1_671.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q590235880 : Nat.primeCounting' 590235880 = 30841235 :=
  W854.LastRank19.point 205940 30838536 W854.LastRank19.boundary671 checked1_671.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q590235899 : Nat.primeCounting' 590235899 = 30841237 :=
  W854.LastRank19.point 205949 30838538 W854.LastRank19.boundary671 checked1_671.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q590236146 : Nat.primeCounting' 590236146 = 30841245 :=
  W854.LastRank19.point 206073 30838546 W854.LastRank19.boundary671 checked1_671.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q590236165 : Nat.primeCounting' 590236165 = 30841247 :=
  W854.LastRank19.point 206082 30838548 W854.LastRank19.boundary671 checked1_671.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q590236317 : Nat.primeCounting' 590236317 = 30841252 :=
  W854.LastRank19.point 206158 30838553 W854.LastRank19.boundary671 checked1_671.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q590236336 : Nat.primeCounting' 590236336 = 30841253 :=
  W854.LastRank19.point 206168 30838554 W854.LastRank19.boundary671 checked1_671.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q590236450 : Nat.primeCounting' 590236450 = 30841258 :=
  W854.LastRank19.point 206225 30838559 W854.LastRank19.boundary671 checked1_671.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q590236469 : Nat.primeCounting' 590236469 = 30841260 :=
  W854.LastRank19.point 206234 30838561 W854.LastRank19.boundary671 checked1_671.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q590236564 : Nat.primeCounting' 590236564 = 30841266 :=
  W854.LastRank19.point 206282 30838567 W854.LastRank19.boundary671 checked1_671.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q590236583 : Nat.primeCounting' 590236583 = 30841267 :=
  W854.LastRank19.point 206291 30838568 W854.LastRank19.boundary671 checked1_671.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q590236716 : Nat.primeCounting' 590236716 = 30841279 :=
  W854.LastRank19.point 206358 30838580 W854.LastRank19.boundary671 checked1_671.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q590236735 : Nat.primeCounting' 590236735 = 30841280 :=
  W854.LastRank19.point 206367 30838581 W854.LastRank19.boundary671 checked1_671.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q590236963 : Nat.primeCounting' 590236963 = 30841288 :=
  W854.LastRank19.point 206481 30838589 W854.LastRank19.boundary671 checked1_671.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q590236982 : Nat.primeCounting' 590236982 = 30841290 :=
  W854.LastRank19.point 206491 30838591 W854.LastRank19.boundary671 checked1_671.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q590237153 : Nat.primeCounting' 590237153 = 30841297 :=
  W854.LastRank19.point 206576 30838598 W854.LastRank19.boundary671 checked1_671.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q590237172 : Nat.primeCounting' 590237172 = 30841298 :=
  W854.LastRank19.point 206586 30838599 W854.LastRank19.boundary671 checked1_671.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q590237305 : Nat.primeCounting' 590237305 = 30841301 :=
  W854.LastRank19.point 206652 30838602 W854.LastRank19.boundary671 checked1_671.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q590237324 : Nat.primeCounting' 590237324 = 30841303 :=
  W854.LastRank19.point 206662 30838604 W854.LastRank19.boundary671 checked1_671.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q590237381 : Nat.primeCounting' 590237381 = 30841304 :=
  W854.LastRank19.point 206690 30838605 W854.LastRank19.boundary671 checked1_671.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q590237400 : Nat.primeCounting' 590237400 = 30841306 :=
  W854.LastRank19.point 206700 30838607 W854.LastRank19.boundary671 checked1_671.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q590237438 : Nat.primeCounting' 590237438 = 30841307 :=
  W854.LastRank19.point 206719 30838608 W854.LastRank19.boundary671 checked1_671.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q590237457 : Nat.primeCounting' 590237457 = 30841309 :=
  W854.LastRank19.point 206728 30838610 W854.LastRank19.boundary671 checked1_671.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q590237495 : Nat.primeCounting' 590237495 = 30841309 :=
  W854.LastRank19.point 206747 30838610 W854.LastRank19.boundary671 checked1_671.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q590237514 : Nat.primeCounting' 590237514 = 30841310 :=
  W854.LastRank19.point 206757 30838611 W854.LastRank19.boundary671 checked1_671.down

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q590237552 : Nat.primeCounting' 590237552 = 30841310 :=
  W854.LastRank19.point 206776 30838611 W854.LastRank19.boundary671 checked1_671.down

end W854.BasinRanks

#print axioms W854.BasinRanks.q590237552
