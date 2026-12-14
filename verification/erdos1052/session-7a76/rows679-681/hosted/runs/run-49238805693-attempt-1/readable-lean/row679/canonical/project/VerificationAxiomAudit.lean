import PureNumericDefault
import lemmas.H3ResidualF2f3.Composition
import lemmas.H3SegmentedF2f3.Adapter
import lemmas.E1052Session7a76.Row679.Cursors
import lemmas.E1052Session7a76.Row679.Segment00
import lemmas.E1052Session7a76.Row679.Segment01
import lemmas.E1052Session7a76.Row679.Segment02
import lemmas.E1052Session7a76.Row679.Segment03
import lemmas.E1052Session7a76.Row679.Segment04
import lemmas.E1052Session7a76.Row679.Segment05
import lemmas.E1052Session7a76.Row679.Segment06
import lemmas.E1052Session7a76.Row679.Segment07
import lemmas.E1052Session7a76.Row679.Segment08
import lemmas.E1052Session7a76.Row679.Segment09
import lemmas.E1052Session7a76.Row679.Segment10
import lemmas.E1052Session7a76.Row679.Segment11
import lemmas.E1052Session7a76.Row679.Segment12
import lemmas.E1052Session7a76.Row679.Segment13
import lemmas.E1052Session7a76.Row679.Segment14
import lemmas.E1052Session7a76.Row679.Segment15
import lemmas.E1052Session7a76.Row679.Segment16
import lemmas.E1052Session7a76.Row679.Segment17
import lemmas.E1052Session7a76.Row679.Segment18
import lemmas.E1052Session7a76.Row679.Segment19
import lemmas.E1052Session7a76.Row679.Segment20
import lemmas.E1052Session7a76.Row679.Segment21
import lemmas.E1052Session7a76.Row679.Segment22
import lemmas.E1052Session7a76.Row679.Segment23
import lemmas.E1052Session7a76.Row679.Segment24
import lemmas.E1052Session7a76.Row679.Segment25
import lemmas.E1052Session7a76.Row679.Segment26
import lemmas.E1052Session7a76.Row679.Segment27
import lemmas.E1052Session7a76.Row679.Segment28
import lemmas.E1052Session7a76.Row679.Segment29
import lemmas.E1052Session7a76.Row679.Segment30
import lemmas.E1052Session7a76.Row679.Segment31
import lemmas.E1052Session7a76.Row679.Segment32
import lemmas.E1052Session7a76.Row679.Segment33
import lemmas.E1052Session7a76.Row679.Segment34
import lemmas.E1052Session7a76.Row679.Segment35
import lemmas.E1052Session7a76.Row679.Segment36
import lemmas.E1052Session7a76.Row679.Segment37
import lemmas.E1052Session7a76.Row679.Segment38
import lemmas.E1052Session7a76.Row679.Segment39
import lemmas.E1052Session7a76.Row679.Segment40
import lemmas.E1052Session7a76.Row679.Segment41
import lemmas.E1052Session7a76.Row679.Segment42
import lemmas.E1052Session7a76.Row679.Segment43
import lemmas.E1052Session7a76.Row679.Segment44
import lemmas.E1052Session7a76.Row679.Final
import review.Row679Contract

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
#print axioms E1052Session7a76.Row679.initial
#print axioms E1052Session7a76.Row679.cutoff_exact
#print axioms E1052Session7a76.Row679.segment00
#print axioms E1052Session7a76.Row679.segment01
#print axioms E1052Session7a76.Row679.segment02
#print axioms E1052Session7a76.Row679.segment03
#print axioms E1052Session7a76.Row679.segment04
#print axioms E1052Session7a76.Row679.segment05
#print axioms E1052Session7a76.Row679.segment06
#print axioms E1052Session7a76.Row679.segment07
#print axioms E1052Session7a76.Row679.segment08
#print axioms E1052Session7a76.Row679.segment09
#print axioms E1052Session7a76.Row679.segment10
#print axioms E1052Session7a76.Row679.segment11
#print axioms E1052Session7a76.Row679.segment12
#print axioms E1052Session7a76.Row679.segment13
#print axioms E1052Session7a76.Row679.segment14
#print axioms E1052Session7a76.Row679.segment15
#print axioms E1052Session7a76.Row679.segment16
#print axioms E1052Session7a76.Row679.segment17
#print axioms E1052Session7a76.Row679.segment18
#print axioms E1052Session7a76.Row679.segment19
#print axioms E1052Session7a76.Row679.segment20
#print axioms E1052Session7a76.Row679.segment21
#print axioms E1052Session7a76.Row679.segment22
#print axioms E1052Session7a76.Row679.segment23
#print axioms E1052Session7a76.Row679.segment24
#print axioms E1052Session7a76.Row679.segment25
#print axioms E1052Session7a76.Row679.segment26
#print axioms E1052Session7a76.Row679.segment27
#print axioms E1052Session7a76.Row679.segment28
#print axioms E1052Session7a76.Row679.segment29
#print axioms E1052Session7a76.Row679.segment30
#print axioms E1052Session7a76.Row679.segment31
#print axioms E1052Session7a76.Row679.segment32
#print axioms E1052Session7a76.Row679.segment33
#print axioms E1052Session7a76.Row679.segment34
#print axioms E1052Session7a76.Row679.segment35
#print axioms E1052Session7a76.Row679.segment36
#print axioms E1052Session7a76.Row679.segment37
#print axioms E1052Session7a76.Row679.segment38
#print axioms E1052Session7a76.Row679.segment39
#print axioms E1052Session7a76.Row679.segment40
#print axioms E1052Session7a76.Row679.segment41
#print axioms E1052Session7a76.Row679.segment42
#print axioms E1052Session7a76.Row679.segment43
#print axioms E1052Session7a76.Row679.segment44
#print axioms E1052Session7a76.Row679.residual_closed
#print axioms E1052Session7a76.Row679.position
#print axioms E1052Session7a76.Row679.accepted
#print axioms E1052Session7a76.Row679.closed
#print axioms E1052Session7a76.Row679Review.position_exact
#print axioms E1052Session7a76.Row679Review.accepted_exact
#print axioms E1052Session7a76.Row679Review.closed_exact
