import lemmas.E1052SessionA4gm.Row758.Binding
import lemmas.E1052SessionA4gm.Row696.Composition
import lemmas.E1052SessionA4gm.Row758.Seg000
import lemmas.E1052SessionA4gm.Row758.Seg001
import lemmas.E1052SessionA4gm.Row758.Seg002
import lemmas.E1052SessionA4gm.Row758.Seg003
import lemmas.E1052SessionA4gm.Row758.Seg004
import lemmas.E1052SessionA4gm.Row758.Seg005
import lemmas.E1052SessionA4gm.Row758.Seg006
import lemmas.E1052SessionA4gm.Row758.Seg007
import lemmas.E1052SessionA4gm.Row758.Seg008
import lemmas.E1052SessionA4gm.Row758.Seg009
import lemmas.E1052SessionA4gm.Row758.Seg010
import lemmas.E1052SessionA4gm.Row758.Seg011
import lemmas.E1052SessionA4gm.Row758.Seg012
import lemmas.E1052SessionA4gm.Row758.Seg013
import lemmas.E1052SessionA4gm.Row758.Seg014
import lemmas.E1052SessionA4gm.Row758.Seg015
import lemmas.E1052SessionA4gm.Row758.Seg016
import lemmas.E1052SessionA4gm.Row758.Seg017
import lemmas.E1052SessionA4gm.Row758.Seg018
import lemmas.E1052SessionA4gm.Row758.Seg019
import lemmas.E1052SessionA4gm.Row758.Seg020
import lemmas.E1052SessionA4gm.Row758.Seg021
import lemmas.E1052SessionA4gm.Row758.Seg022
import lemmas.E1052SessionA4gm.Row758.Seg023
import lemmas.E1052SessionA4gm.Row758.Seg024
import lemmas.E1052SessionA4gm.Row758.Seg025
import lemmas.E1052SessionA4gm.Row758.Seg026
import lemmas.E1052SessionA4gm.Row758.Seg027
import lemmas.E1052SessionA4gm.Row758.Seg028
import lemmas.E1052SessionA4gm.Row758.Seg029
import lemmas.E1052SessionA4gm.Row758.Seg030
import lemmas.E1052SessionA4gm.Row758.Seg031
import lemmas.E1052SessionA4gm.Row758.Seg032
import lemmas.E1052SessionA4gm.Row758.Seg033
import lemmas.E1052SessionA4gm.Row758.Seg034

/-! Original row758 closure from independently checked full-field packed segments.
The native witnesses supply only literals. Every edge is checked by kernel reduction,
and the exact fuel-composition and decoder bridges retain the original predicate.
Certificate authorship is inherited unchanged; proof assembly sess-20261214-0603-a4gm. -/

namespace E1052SessionA4gm.Row758

open WitegForest

private theorem complete_cursor_run :
    packedAdvance WitegSingleExceptions.filter
      (WitegRawTerminals.valueAt (makeConfig 9397 53 .ordinary).tailCap
        (WitegDyadicFast.fastTable 9397 53 (2 ^ 53)))
      (makeConfig 9397 53 .ordinary) 1052 Checkpoints.c000.1 Checkpoints.c000.2 =
        some Checkpoints.c035 := by
  have s000 := E1052SessionA4gm.Row696.packedAdvance_of_checkPackedSegment
    WitegSingleExceptions.filter 9397 53 .ordinary (2 ^ 53) 32
    Checkpoints.c000 Checkpoints.c001 checked000
  have s001 := E1052SessionA4gm.Row696.packedAdvance_of_checkPackedSegment
    WitegSingleExceptions.filter 9397 53 .ordinary (2 ^ 53) 32
    Checkpoints.c001 Checkpoints.c002 checked001
  have joined002 := E1052SessionA4gm.Row696.packedAdvance_of_segments
    _ _ _ 32 32 Checkpoints.c000
    Checkpoints.c001 Checkpoints.c002 s000 s001
  have s002 := E1052SessionA4gm.Row696.packedAdvance_of_checkPackedSegment
    WitegSingleExceptions.filter 9397 53 .ordinary (2 ^ 53) 32
    Checkpoints.c002 Checkpoints.c003 checked002
  have joined003 := E1052SessionA4gm.Row696.packedAdvance_of_segments
    _ _ _ 64 32 Checkpoints.c000
    Checkpoints.c002 Checkpoints.c003 joined002 s002
  have s003 := E1052SessionA4gm.Row696.packedAdvance_of_checkPackedSegment
    WitegSingleExceptions.filter 9397 53 .ordinary (2 ^ 53) 32
    Checkpoints.c003 Checkpoints.c004 checked003
  have joined004 := E1052SessionA4gm.Row696.packedAdvance_of_segments
    _ _ _ 96 32 Checkpoints.c000
    Checkpoints.c003 Checkpoints.c004 joined003 s003
  have s004 := E1052SessionA4gm.Row696.packedAdvance_of_checkPackedSegment
    WitegSingleExceptions.filter 9397 53 .ordinary (2 ^ 53) 32
    Checkpoints.c004 Checkpoints.c005 checked004
  have joined005 := E1052SessionA4gm.Row696.packedAdvance_of_segments
    _ _ _ 128 32 Checkpoints.c000
    Checkpoints.c004 Checkpoints.c005 joined004 s004
  have s005 := E1052SessionA4gm.Row696.packedAdvance_of_checkPackedSegment
    WitegSingleExceptions.filter 9397 53 .ordinary (2 ^ 53) 32
    Checkpoints.c005 Checkpoints.c006 checked005
  have joined006 := E1052SessionA4gm.Row696.packedAdvance_of_segments
    _ _ _ 160 32 Checkpoints.c000
    Checkpoints.c005 Checkpoints.c006 joined005 s005
  have s006 := E1052SessionA4gm.Row696.packedAdvance_of_checkPackedSegment
    WitegSingleExceptions.filter 9397 53 .ordinary (2 ^ 53) 32
    Checkpoints.c006 Checkpoints.c007 checked006
  have joined007 := E1052SessionA4gm.Row696.packedAdvance_of_segments
    _ _ _ 192 32 Checkpoints.c000
    Checkpoints.c006 Checkpoints.c007 joined006 s006
  have s007 := E1052SessionA4gm.Row696.packedAdvance_of_checkPackedSegment
    WitegSingleExceptions.filter 9397 53 .ordinary (2 ^ 53) 32
    Checkpoints.c007 Checkpoints.c008 checked007
  have joined008 := E1052SessionA4gm.Row696.packedAdvance_of_segments
    _ _ _ 224 32 Checkpoints.c000
    Checkpoints.c007 Checkpoints.c008 joined007 s007
  have s008 := E1052SessionA4gm.Row696.packedAdvance_of_checkPackedSegment
    WitegSingleExceptions.filter 9397 53 .ordinary (2 ^ 53) 32
    Checkpoints.c008 Checkpoints.c009 checked008
  have joined009 := E1052SessionA4gm.Row696.packedAdvance_of_segments
    _ _ _ 256 32 Checkpoints.c000
    Checkpoints.c008 Checkpoints.c009 joined008 s008
  have s009 := E1052SessionA4gm.Row696.packedAdvance_of_checkPackedSegment
    WitegSingleExceptions.filter 9397 53 .ordinary (2 ^ 53) 32
    Checkpoints.c009 Checkpoints.c010 checked009
  have joined010 := E1052SessionA4gm.Row696.packedAdvance_of_segments
    _ _ _ 288 32 Checkpoints.c000
    Checkpoints.c009 Checkpoints.c010 joined009 s009
  have s010 := E1052SessionA4gm.Row696.packedAdvance_of_checkPackedSegment
    WitegSingleExceptions.filter 9397 53 .ordinary (2 ^ 53) 32
    Checkpoints.c010 Checkpoints.c011 checked010
  have joined011 := E1052SessionA4gm.Row696.packedAdvance_of_segments
    _ _ _ 320 32 Checkpoints.c000
    Checkpoints.c010 Checkpoints.c011 joined010 s010
  have s011 := E1052SessionA4gm.Row696.packedAdvance_of_checkPackedSegment
    WitegSingleExceptions.filter 9397 53 .ordinary (2 ^ 53) 32
    Checkpoints.c011 Checkpoints.c012 checked011
  have joined012 := E1052SessionA4gm.Row696.packedAdvance_of_segments
    _ _ _ 352 32 Checkpoints.c000
    Checkpoints.c011 Checkpoints.c012 joined011 s011
  have s012 := E1052SessionA4gm.Row696.packedAdvance_of_checkPackedSegment
    WitegSingleExceptions.filter 9397 53 .ordinary (2 ^ 53) 32
    Checkpoints.c012 Checkpoints.c013 checked012
  have joined013 := E1052SessionA4gm.Row696.packedAdvance_of_segments
    _ _ _ 384 32 Checkpoints.c000
    Checkpoints.c012 Checkpoints.c013 joined012 s012
  have s013 := E1052SessionA4gm.Row696.packedAdvance_of_checkPackedSegment
    WitegSingleExceptions.filter 9397 53 .ordinary (2 ^ 53) 32
    Checkpoints.c013 Checkpoints.c014 checked013
  have joined014 := E1052SessionA4gm.Row696.packedAdvance_of_segments
    _ _ _ 416 32 Checkpoints.c000
    Checkpoints.c013 Checkpoints.c014 joined013 s013
  have s014 := E1052SessionA4gm.Row696.packedAdvance_of_checkPackedSegment
    WitegSingleExceptions.filter 9397 53 .ordinary (2 ^ 53) 32
    Checkpoints.c014 Checkpoints.c015 checked014
  have joined015 := E1052SessionA4gm.Row696.packedAdvance_of_segments
    _ _ _ 448 32 Checkpoints.c000
    Checkpoints.c014 Checkpoints.c015 joined014 s014
  have s015 := E1052SessionA4gm.Row696.packedAdvance_of_checkPackedSegment
    WitegSingleExceptions.filter 9397 53 .ordinary (2 ^ 53) 32
    Checkpoints.c015 Checkpoints.c016 checked015
  have joined016 := E1052SessionA4gm.Row696.packedAdvance_of_segments
    _ _ _ 480 32 Checkpoints.c000
    Checkpoints.c015 Checkpoints.c016 joined015 s015
  have s016 := E1052SessionA4gm.Row696.packedAdvance_of_checkPackedSegment
    WitegSingleExceptions.filter 9397 53 .ordinary (2 ^ 53) 32
    Checkpoints.c016 Checkpoints.c017 checked016
  have joined017 := E1052SessionA4gm.Row696.packedAdvance_of_segments
    _ _ _ 512 32 Checkpoints.c000
    Checkpoints.c016 Checkpoints.c017 joined016 s016
  have s017 := E1052SessionA4gm.Row696.packedAdvance_of_checkPackedSegment
    WitegSingleExceptions.filter 9397 53 .ordinary (2 ^ 53) 32
    Checkpoints.c017 Checkpoints.c018 checked017
  have joined018 := E1052SessionA4gm.Row696.packedAdvance_of_segments
    _ _ _ 544 32 Checkpoints.c000
    Checkpoints.c017 Checkpoints.c018 joined017 s017
  have s018 := E1052SessionA4gm.Row696.packedAdvance_of_checkPackedSegment
    WitegSingleExceptions.filter 9397 53 .ordinary (2 ^ 53) 32
    Checkpoints.c018 Checkpoints.c019 checked018
  have joined019 := E1052SessionA4gm.Row696.packedAdvance_of_segments
    _ _ _ 576 32 Checkpoints.c000
    Checkpoints.c018 Checkpoints.c019 joined018 s018
  have s019 := E1052SessionA4gm.Row696.packedAdvance_of_checkPackedSegment
    WitegSingleExceptions.filter 9397 53 .ordinary (2 ^ 53) 32
    Checkpoints.c019 Checkpoints.c020 checked019
  have joined020 := E1052SessionA4gm.Row696.packedAdvance_of_segments
    _ _ _ 608 32 Checkpoints.c000
    Checkpoints.c019 Checkpoints.c020 joined019 s019
  have s020 := E1052SessionA4gm.Row696.packedAdvance_of_checkPackedSegment
    WitegSingleExceptions.filter 9397 53 .ordinary (2 ^ 53) 32
    Checkpoints.c020 Checkpoints.c021 checked020
  have joined021 := E1052SessionA4gm.Row696.packedAdvance_of_segments
    _ _ _ 640 32 Checkpoints.c000
    Checkpoints.c020 Checkpoints.c021 joined020 s020
  have s021 := E1052SessionA4gm.Row696.packedAdvance_of_checkPackedSegment
    WitegSingleExceptions.filter 9397 53 .ordinary (2 ^ 53) 32
    Checkpoints.c021 Checkpoints.c022 checked021
  have joined022 := E1052SessionA4gm.Row696.packedAdvance_of_segments
    _ _ _ 672 32 Checkpoints.c000
    Checkpoints.c021 Checkpoints.c022 joined021 s021
  have s022 := E1052SessionA4gm.Row696.packedAdvance_of_checkPackedSegment
    WitegSingleExceptions.filter 9397 53 .ordinary (2 ^ 53) 32
    Checkpoints.c022 Checkpoints.c023 checked022
  have joined023 := E1052SessionA4gm.Row696.packedAdvance_of_segments
    _ _ _ 704 32 Checkpoints.c000
    Checkpoints.c022 Checkpoints.c023 joined022 s022
  have s023 := E1052SessionA4gm.Row696.packedAdvance_of_checkPackedSegment
    WitegSingleExceptions.filter 9397 53 .ordinary (2 ^ 53) 32
    Checkpoints.c023 Checkpoints.c024 checked023
  have joined024 := E1052SessionA4gm.Row696.packedAdvance_of_segments
    _ _ _ 736 32 Checkpoints.c000
    Checkpoints.c023 Checkpoints.c024 joined023 s023
  have s024 := E1052SessionA4gm.Row696.packedAdvance_of_checkPackedSegment
    WitegSingleExceptions.filter 9397 53 .ordinary (2 ^ 53) 32
    Checkpoints.c024 Checkpoints.c025 checked024
  have joined025 := E1052SessionA4gm.Row696.packedAdvance_of_segments
    _ _ _ 768 32 Checkpoints.c000
    Checkpoints.c024 Checkpoints.c025 joined024 s024
  have s025 := E1052SessionA4gm.Row696.packedAdvance_of_checkPackedSegment
    WitegSingleExceptions.filter 9397 53 .ordinary (2 ^ 53) 32
    Checkpoints.c025 Checkpoints.c026 checked025
  have joined026 := E1052SessionA4gm.Row696.packedAdvance_of_segments
    _ _ _ 800 32 Checkpoints.c000
    Checkpoints.c025 Checkpoints.c026 joined025 s025
  have s026 := E1052SessionA4gm.Row696.packedAdvance_of_checkPackedSegment
    WitegSingleExceptions.filter 9397 53 .ordinary (2 ^ 53) 32
    Checkpoints.c026 Checkpoints.c027 checked026
  have joined027 := E1052SessionA4gm.Row696.packedAdvance_of_segments
    _ _ _ 832 32 Checkpoints.c000
    Checkpoints.c026 Checkpoints.c027 joined026 s026
  have s027 := E1052SessionA4gm.Row696.packedAdvance_of_checkPackedSegment
    WitegSingleExceptions.filter 9397 53 .ordinary (2 ^ 53) 32
    Checkpoints.c027 Checkpoints.c028 checked027
  have joined028 := E1052SessionA4gm.Row696.packedAdvance_of_segments
    _ _ _ 864 32 Checkpoints.c000
    Checkpoints.c027 Checkpoints.c028 joined027 s027
  have s028 := E1052SessionA4gm.Row696.packedAdvance_of_checkPackedSegment
    WitegSingleExceptions.filter 9397 53 .ordinary (2 ^ 53) 32
    Checkpoints.c028 Checkpoints.c029 checked028
  have joined029 := E1052SessionA4gm.Row696.packedAdvance_of_segments
    _ _ _ 896 32 Checkpoints.c000
    Checkpoints.c028 Checkpoints.c029 joined028 s028
  have s029 := E1052SessionA4gm.Row696.packedAdvance_of_checkPackedSegment
    WitegSingleExceptions.filter 9397 53 .ordinary (2 ^ 53) 32
    Checkpoints.c029 Checkpoints.c030 checked029
  have joined030 := E1052SessionA4gm.Row696.packedAdvance_of_segments
    _ _ _ 928 32 Checkpoints.c000
    Checkpoints.c029 Checkpoints.c030 joined029 s029
  have s030 := E1052SessionA4gm.Row696.packedAdvance_of_checkPackedSegment
    WitegSingleExceptions.filter 9397 53 .ordinary (2 ^ 53) 32
    Checkpoints.c030 Checkpoints.c031 checked030
  have joined031 := E1052SessionA4gm.Row696.packedAdvance_of_segments
    _ _ _ 960 32 Checkpoints.c000
    Checkpoints.c030 Checkpoints.c031 joined030 s030
  have s031 := E1052SessionA4gm.Row696.packedAdvance_of_checkPackedSegment
    WitegSingleExceptions.filter 9397 53 .ordinary (2 ^ 53) 32
    Checkpoints.c031 Checkpoints.c032 checked031
  have joined032 := E1052SessionA4gm.Row696.packedAdvance_of_segments
    _ _ _ 992 32 Checkpoints.c000
    Checkpoints.c031 Checkpoints.c032 joined031 s031
  have s032 := E1052SessionA4gm.Row696.packedAdvance_of_checkPackedSegment
    WitegSingleExceptions.filter 9397 53 .ordinary (2 ^ 53) 26
    Checkpoints.c032 Checkpoints.c033 checked032
  have joined033 := E1052SessionA4gm.Row696.packedAdvance_of_segments
    _ _ _ 1024 26 Checkpoints.c000
    Checkpoints.c032 Checkpoints.c033 joined032 s032
  have s033 := E1052SessionA4gm.Row696.packedAdvance_of_checkPackedSegment
    WitegSingleExceptions.filter 9397 53 .ordinary (2 ^ 53) 1
    Checkpoints.c033 Checkpoints.c034 checked033
  have joined034 := E1052SessionA4gm.Row696.packedAdvance_of_segments
    _ _ _ 1050 1 Checkpoints.c000
    Checkpoints.c033 Checkpoints.c034 joined033 s033
  have s034 := E1052SessionA4gm.Row696.packedAdvance_of_checkPackedSegment
    WitegSingleExceptions.filter 9397 53 .ordinary (2 ^ 53) 1
    Checkpoints.c034 Checkpoints.c035 checked034
  have joined035 := E1052SessionA4gm.Row696.packedAdvance_of_segments
    _ _ _ 1051 1 Checkpoints.c000
    Checkpoints.c034 Checkpoints.c035 joined034 s034
  exact joined035

theorem advance_complete :
    packedAdvance WitegSingleExceptions.filter
      (WitegRawTerminals.valueAt (makeConfig 9397 53 .ordinary).tailCap
        (WitegDyadicFast.fastTable 9397 53 (2 ^ (cell % 128))))
      (makeConfig 9397 53 .ordinary) 1052
      [(55, some ⟨2048, [31, 223, 607], Fraction.one⟩)] (cell >>> 7) =
        some ([], 0) := by
  exact complete_cursor_run

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : WitegNumericInstructions.test .ordinary 9397 cell = true := by
  apply packed_test_of_advance .ordinary 9397 cell 1052
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact advance_complete

theorem closed : (searchMode 9397 53 .ordinary).unresolved = 0 :=
  WitegNumericInstructions.single .ordinary 9397 cell accepted

end E1052SessionA4gm.Row758
