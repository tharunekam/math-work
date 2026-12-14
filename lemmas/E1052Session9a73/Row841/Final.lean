import lemmas.E1052Session9a73.Row841.Checkpoints
import lemmas.E1052Session9a73.Row841.Segment060
import lemmas.E1052Session9a73.Row841.Segment000
import lemmas.E1052Session9a73.Row841.Segment119
import lemmas.E1052Session9a73.Row841.Batch000
import lemmas.E1052Session9a73.Row841.Batch001
import lemmas.E1052Session9a73.Row841.Batch002
import lemmas.E1052Session9a73.Row841.Batch003
import lemmas.E1052Session9a73.Row841.Batch004
import lemmas.E1052Session9a73.Row841.Batch005
import lemmas.E1052Session9a73.Row841.Batch006
import lemmas.E1052Session9a73.Row841.Batch007
import lemmas.E1052Session9a73.Row841.Batch008
import lemmas.E1052Session9a73.Row841.Batch009
import lemmas.E1052Session9a73.Row841.Batch010
import lemmas.E1052Session9a73.Row841.Batch011
import lemmas.E1052Session9a73.Row841.Batch012
import lemmas.E1052Session9a73.Row841.Batch013
import lemmas.E1052Session9a73.Row841.Batch014
/-!
# Complete original six-hole row 10321 from exact bounded segments

Session sess-20261214-0600-9a73 composes all 120 original-decoder transitions.
The total is 3837 actions, including the four zero opcodes after the 3833
explicitly encoded base-nine digits. The paths and numeric code are checked
at every segment; no unproved numerical premise enters this theorem.

Original mathematics, numeric verifier and certificate retain the authorship
recorded in PureNumericDefault and ced9's original CellSixHoles10321 source.
-/

namespace E1052Session9a73.Row841

open WitegForest WitegNumericInstructions WitegRejectedCover H3ResidualF2f3

/-- Symbolic endpoint transport keeps the exact frontier and both codes
explicit, without unfolding the original numerical run during assembly. -/
private theorem finish_frontier (P : Nat → Nat → Bool)
    (price : Nat → Fraction) (c : Config) (root : Item)
    (start finish : Option Path) (initial startCode finishCode : Nat)
    (hs : start = some []) (hf : finish = none)
    (hc : startCode = initial) (hz : finishCode = 0)
    (h : frontierResidual P price c root start startCode =
      frontierResidual P price c root finish finishCode) :
    residual P price c [root] initial = some 0 := by
  subst start
  subst finish
  subst startCode
  subst finishCode
  exact (frontierResidual_initial P price c root initial).symm.trans
    (h.trans (frontierResidual_terminal P price c root 0))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : sixHoleRows[32]? = some 10321 ∧
    sixHolesCells[32]? = some cell := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem configuration_valid : (makeConfig 10321 53 .sixHoles).valid = true := by
  decide +kernel

theorem base_positive : 0 < (10321 : Nat) := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem cutoff_gt_four : 4 < cut := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem denominator_positive : 0 < (makeConfig 10321 53 .sixHoles).tailCap.den := by
  decide +kernel

theorem initial_code : codeAt 0 = initialCode := by
  simp only [codeAt, Nat.pow_zero, Nat.div_one]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem terminal_code : codeAt 3837 = 0 := by decide +kernel

/-- Every segment participates, ending only after all 3837 original actions. -/
theorem complete_frontier : R path000 (codeAt 0) = R path120 (codeAt 3837) := by
  calc
    R path000 (codeAt 0) = R path001 (codeAt 32) := transition000
    _ = R path002 (codeAt 64) := transition001
    _ = R path003 (codeAt 96) := transition002
    _ = R path004 (codeAt 128) := transition003
    _ = R path005 (codeAt 160) := transition004
    _ = R path006 (codeAt 192) := transition005
    _ = R path007 (codeAt 224) := transition006
    _ = R path008 (codeAt 256) := transition007
    _ = R path009 (codeAt 288) := transition008
    _ = R path010 (codeAt 320) := transition009
    _ = R path011 (codeAt 352) := transition010
    _ = R path012 (codeAt 384) := transition011
    _ = R path013 (codeAt 416) := transition012
    _ = R path014 (codeAt 448) := transition013
    _ = R path015 (codeAt 480) := transition014
    _ = R path016 (codeAt 512) := transition015
    _ = R path017 (codeAt 544) := transition016
    _ = R path018 (codeAt 576) := transition017
    _ = R path019 (codeAt 608) := transition018
    _ = R path020 (codeAt 640) := transition019
    _ = R path021 (codeAt 672) := transition020
    _ = R path022 (codeAt 704) := transition021
    _ = R path023 (codeAt 736) := transition022
    _ = R path024 (codeAt 768) := transition023
    _ = R path025 (codeAt 800) := transition024
    _ = R path026 (codeAt 832) := transition025
    _ = R path027 (codeAt 864) := transition026
    _ = R path028 (codeAt 896) := transition027
    _ = R path029 (codeAt 928) := transition028
    _ = R path030 (codeAt 960) := transition029
    _ = R path031 (codeAt 992) := transition030
    _ = R path032 (codeAt 1024) := transition031
    _ = R path033 (codeAt 1056) := transition032
    _ = R path034 (codeAt 1088) := transition033
    _ = R path035 (codeAt 1120) := transition034
    _ = R path036 (codeAt 1152) := transition035
    _ = R path037 (codeAt 1184) := transition036
    _ = R path038 (codeAt 1216) := transition037
    _ = R path039 (codeAt 1248) := transition038
    _ = R path040 (codeAt 1280) := transition039
    _ = R path041 (codeAt 1312) := transition040
    _ = R path042 (codeAt 1344) := transition041
    _ = R path043 (codeAt 1376) := transition042
    _ = R path044 (codeAt 1408) := transition043
    _ = R path045 (codeAt 1440) := transition044
    _ = R path046 (codeAt 1472) := transition045
    _ = R path047 (codeAt 1504) := transition046
    _ = R path048 (codeAt 1536) := transition047
    _ = R path049 (codeAt 1568) := transition048
    _ = R path050 (codeAt 1600) := transition049
    _ = R path051 (codeAt 1632) := transition050
    _ = R path052 (codeAt 1664) := transition051
    _ = R path053 (codeAt 1696) := transition052
    _ = R path054 (codeAt 1728) := transition053
    _ = R path055 (codeAt 1760) := transition054
    _ = R path056 (codeAt 1792) := transition055
    _ = R path057 (codeAt 1824) := transition056
    _ = R path058 (codeAt 1856) := transition057
    _ = R path059 (codeAt 1888) := transition058
    _ = R path060 (codeAt 1920) := transition059
    _ = R path061 (codeAt 1952) := transition060
    _ = R path062 (codeAt 1984) := transition061
    _ = R path063 (codeAt 2016) := transition062
    _ = R path064 (codeAt 2048) := transition063
    _ = R path065 (codeAt 2080) := transition064
    _ = R path066 (codeAt 2112) := transition065
    _ = R path067 (codeAt 2144) := transition066
    _ = R path068 (codeAt 2176) := transition067
    _ = R path069 (codeAt 2208) := transition068
    _ = R path070 (codeAt 2240) := transition069
    _ = R path071 (codeAt 2272) := transition070
    _ = R path072 (codeAt 2304) := transition071
    _ = R path073 (codeAt 2336) := transition072
    _ = R path074 (codeAt 2368) := transition073
    _ = R path075 (codeAt 2400) := transition074
    _ = R path076 (codeAt 2432) := transition075
    _ = R path077 (codeAt 2464) := transition076
    _ = R path078 (codeAt 2496) := transition077
    _ = R path079 (codeAt 2528) := transition078
    _ = R path080 (codeAt 2560) := transition079
    _ = R path081 (codeAt 2592) := transition080
    _ = R path082 (codeAt 2624) := transition081
    _ = R path083 (codeAt 2656) := transition082
    _ = R path084 (codeAt 2688) := transition083
    _ = R path085 (codeAt 2720) := transition084
    _ = R path086 (codeAt 2752) := transition085
    _ = R path087 (codeAt 2784) := transition086
    _ = R path088 (codeAt 2816) := transition087
    _ = R path089 (codeAt 2848) := transition088
    _ = R path090 (codeAt 2880) := transition089
    _ = R path091 (codeAt 2912) := transition090
    _ = R path092 (codeAt 2944) := transition091
    _ = R path093 (codeAt 2976) := transition092
    _ = R path094 (codeAt 3008) := transition093
    _ = R path095 (codeAt 3040) := transition094
    _ = R path096 (codeAt 3072) := transition095
    _ = R path097 (codeAt 3104) := transition096
    _ = R path098 (codeAt 3136) := transition097
    _ = R path099 (codeAt 3168) := transition098
    _ = R path100 (codeAt 3200) := transition099
    _ = R path101 (codeAt 3232) := transition100
    _ = R path102 (codeAt 3264) := transition101
    _ = R path103 (codeAt 3296) := transition102
    _ = R path104 (codeAt 3328) := transition103
    _ = R path105 (codeAt 3360) := transition104
    _ = R path106 (codeAt 3392) := transition105
    _ = R path107 (codeAt 3424) := transition106
    _ = R path108 (codeAt 3456) := transition107
    _ = R path109 (codeAt 3488) := transition108
    _ = R path110 (codeAt 3520) := transition109
    _ = R path111 (codeAt 3552) := transition110
    _ = R path112 (codeAt 3584) := transition111
    _ = R path113 (codeAt 3616) := transition112
    _ = R path114 (codeAt 3648) := transition113
    _ = R path115 (codeAt 3680) := transition114
    _ = R path116 (codeAt 3712) := transition115
    _ = R path117 (codeAt 3744) := transition116
    _ = R path118 (codeAt 3776) := transition117
    _ = R path119 (codeAt 3808) := transition118
    _ = R path120 (codeAt 3837) := transition119

/-- The chain returns the exact original residual computation with no work
and no certificate code remaining. -/
theorem residual_closed :
    residual WitegSingleExceptions.filter
      (WitegRawTerminals.valueAt (makeConfig 10321 53 .sixHoles).tailCap
        (WitegDyadicFast.fastTable 10321 53 cut))
      (makeConfig 10321 53 .sixHoles) [root] initialCode = some 0 :=
  finish_frontier WitegSingleExceptions.filter
    (WitegRawTerminals.valueAt (makeConfig 10321 53 .sixHoles).tailCap
      (WitegDyadicFast.fastTable 10321 53 cut))
    (makeConfig 10321 53 .sixHoles) root path000 path120 initialCode
    (codeAt 0) (codeAt 3837) rfl rfl initial_code terminal_code complete_frontier

/-- The unchanged original packed Boolean test, proved from exact segments. -/
theorem accepted : test .sixHoles 10321 cell = true := by
  have result := residual_closed
  unfold cut root initialCode at result
  exact test_of_residual .sixHoles 10321 cell configuration_valid base_positive
    cutoff_gt_four denominator_positive result

/-- The original search tree has no unresolved node. -/
theorem closed : (searchMode 10321 53 .sixHoles).unresolved = 0 :=
  single .sixHoles 10321 cell accepted

end E1052Session9a73.Row841
