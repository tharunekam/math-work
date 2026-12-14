import PureNumericDefault
import lemmas.H3ResidualF2f3.Composition
import lemmas.H3SegmentedF2f3.Adapter
import lemmas.E1052Session7a76.Row705.Cursors
import lemmas.E1052Session7a76.Row705.Segment00
import lemmas.E1052Session7a76.Row705.Segment01
import lemmas.E1052Session7a76.Row705.Segment02
import lemmas.E1052Session7a76.Row705.Segment03
import lemmas.E1052Session7a76.Row705.Segment04
import lemmas.E1052Session7a76.Row705.Segment05
import lemmas.E1052Session7a76.Row705.Segment06
import lemmas.E1052Session7a76.Row705.Segment07
import lemmas.E1052Session7a76.Row705.Segment08
import lemmas.E1052Session7a76.Row705.Segment09
import lemmas.E1052Session7a76.Row705.Segment10
import lemmas.E1052Session7a76.Row705.Segment11
import lemmas.E1052Session7a76.Row705.Segment12
import lemmas.E1052Session7a76.Row705.Segment13
import lemmas.E1052Session7a76.Row705.Segment14
import lemmas.E1052Session7a76.Row705.Segment15
import lemmas.E1052Session7a76.Row705.Segment16
import lemmas.E1052Session7a76.Row705.Segment17
import lemmas.E1052Session7a76.Row705.Segment18
import lemmas.E1052Session7a76.Row705.Segment19
import lemmas.E1052Session7a76.Row705.Segment20
import lemmas.E1052Session7a76.Row705.Segment21
import lemmas.E1052Session7a76.Row705.Segment22
import lemmas.E1052Session7a76.Row705.Segment23
import lemmas.E1052Session7a76.Row705.Segment24
import lemmas.E1052Session7a76.Row705.Segment25
import lemmas.E1052Session7a76.Row705.Segment26
import lemmas.E1052Session7a76.Row705.Segment27
import lemmas.E1052Session7a76.Row705.Segment28
import lemmas.E1052Session7a76.Row705.Segment29
import lemmas.E1052Session7a76.Row705.Segment30
import lemmas.E1052Session7a76.Row705.Segment31
import lemmas.E1052Session7a76.Row705.Segment32
import lemmas.E1052Session7a76.Row705.Segment33
import lemmas.E1052Session7a76.Row705.Segment34
import lemmas.E1052Session7a76.Row705.Segment35
import lemmas.E1052Session7a76.Row705.Segment36
import lemmas.E1052Session7a76.Row705.Segment37
import lemmas.E1052Session7a76.Row705.Segment38
import lemmas.E1052Session7a76.Row705.Segment39
import lemmas.E1052Session7a76.Row705.Segment40
import lemmas.E1052Session7a76.Row705.Segment41
import lemmas.E1052Session7a76.Row705.Segment42
import lemmas.E1052Session7a76.Row705.Segment43
import lemmas.E1052Session7a76.Row705.Segment44
import lemmas.E1052Session7a76.Row705.Segment45
import lemmas.E1052Session7a76.Row705.Segment46
import lemmas.E1052Session7a76.Row705.Segment47
import lemmas.E1052Session7a76.Row705.Segment48
import lemmas.E1052Session7a76.Row705.Segment49
import lemmas.E1052Session7a76.Row705.Final
import review.Row705Contract

#print axioms H3ResidualF2f3.residual_singleton
#print axioms H3ResidualF2f3.child_splice
#print axioms H3ResidualF2f3.decode_succ
#print axioms H3ResidualF2f3.advance_preserves_residual
#print axioms H3ResidualF2f3.compose_segments
#print axioms H3ResidualF2f3.decode_of_advance
#print axioms H3ResidualF2f3.decode_of_segment_and_residual
#print axioms H3ResidualF2f3.run_of_residual
#print axioms H3ResidualF2f3.run_of_advance
#print axioms H3ResidualF2f3.test_of_residual
#print axioms H3ResidualF2f3.test_of_advance
#print axioms H3SegmentedF2f3.cachedAdvance_eq
#print axioms H3SegmentedF2f3.checkSegment_sound
#print axioms H3SegmentedF2f3.checkSegment_preserves_residual
#print axioms E1052Session7a76.Row705.initial
#print axioms E1052Session7a76.Row705.cutoff_exact
#print axioms E1052Session7a76.Row705.segment00
#print axioms E1052Session7a76.Row705.segment01
#print axioms E1052Session7a76.Row705.segment02
#print axioms E1052Session7a76.Row705.segment03
#print axioms E1052Session7a76.Row705.segment04
#print axioms E1052Session7a76.Row705.segment05
#print axioms E1052Session7a76.Row705.segment06
#print axioms E1052Session7a76.Row705.segment07
#print axioms E1052Session7a76.Row705.segment08
#print axioms E1052Session7a76.Row705.segment09
#print axioms E1052Session7a76.Row705.segment10
#print axioms E1052Session7a76.Row705.segment11
#print axioms E1052Session7a76.Row705.segment12
#print axioms E1052Session7a76.Row705.segment13
#print axioms E1052Session7a76.Row705.segment14
#print axioms E1052Session7a76.Row705.segment15
#print axioms E1052Session7a76.Row705.segment16
#print axioms E1052Session7a76.Row705.segment17
#print axioms E1052Session7a76.Row705.segment18
#print axioms E1052Session7a76.Row705.segment19
#print axioms E1052Session7a76.Row705.segment20
#print axioms E1052Session7a76.Row705.segment21
#print axioms E1052Session7a76.Row705.segment22
#print axioms E1052Session7a76.Row705.segment23
#print axioms E1052Session7a76.Row705.segment24
#print axioms E1052Session7a76.Row705.segment25
#print axioms E1052Session7a76.Row705.segment26
#print axioms E1052Session7a76.Row705.segment27
#print axioms E1052Session7a76.Row705.segment28
#print axioms E1052Session7a76.Row705.segment29
#print axioms E1052Session7a76.Row705.segment30
#print axioms E1052Session7a76.Row705.segment31
#print axioms E1052Session7a76.Row705.segment32
#print axioms E1052Session7a76.Row705.segment33
#print axioms E1052Session7a76.Row705.segment34
#print axioms E1052Session7a76.Row705.segment35
#print axioms E1052Session7a76.Row705.segment36
#print axioms E1052Session7a76.Row705.segment37
#print axioms E1052Session7a76.Row705.segment38
#print axioms E1052Session7a76.Row705.segment39
#print axioms E1052Session7a76.Row705.segment40
#print axioms E1052Session7a76.Row705.segment41
#print axioms E1052Session7a76.Row705.segment42
#print axioms E1052Session7a76.Row705.segment43
#print axioms E1052Session7a76.Row705.segment44
#print axioms E1052Session7a76.Row705.segment45
#print axioms E1052Session7a76.Row705.segment46
#print axioms E1052Session7a76.Row705.segment47
#print axioms E1052Session7a76.Row705.segment48
#print axioms E1052Session7a76.Row705.segment49
#print axioms E1052Session7a76.Row705.residual_closed
#print axioms E1052Session7a76.Row705.position
#print axioms E1052Session7a76.Row705.accepted
#print axioms E1052Session7a76.Row705.closed
#print axioms E1052Session7a76.Row705Review.position_exact
#print axioms E1052Session7a76.Row705Review.accepted_exact
#print axioms E1052Session7a76.Row705Review.closed_exact
