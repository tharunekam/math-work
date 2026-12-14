import PureNumericDefault
import lemmas.H3ResidualF2f3.Composition
import lemmas.H3SegmentedF2f3.Adapter
import lemmas.E1052Session7a76.Row681.Cursors
import lemmas.E1052Session7a76.Row681.Segment00
import lemmas.E1052Session7a76.Row681.Segment01
import lemmas.E1052Session7a76.Row681.Segment02
import lemmas.E1052Session7a76.Row681.Segment03
import lemmas.E1052Session7a76.Row681.Segment04
import lemmas.E1052Session7a76.Row681.Segment05
import lemmas.E1052Session7a76.Row681.Segment06
import lemmas.E1052Session7a76.Row681.Segment07
import lemmas.E1052Session7a76.Row681.Segment08
import lemmas.E1052Session7a76.Row681.Segment09
import lemmas.E1052Session7a76.Row681.Segment10
import lemmas.E1052Session7a76.Row681.Segment11
import lemmas.E1052Session7a76.Row681.Segment12
import lemmas.E1052Session7a76.Row681.Segment13
import lemmas.E1052Session7a76.Row681.Segment14
import lemmas.E1052Session7a76.Row681.Segment15
import lemmas.E1052Session7a76.Row681.Segment16
import lemmas.E1052Session7a76.Row681.Segment17
import lemmas.E1052Session7a76.Row681.Segment18
import lemmas.E1052Session7a76.Row681.Segment19
import lemmas.E1052Session7a76.Row681.Segment20
import lemmas.E1052Session7a76.Row681.Segment21
import lemmas.E1052Session7a76.Row681.Segment22
import lemmas.E1052Session7a76.Row681.Segment23
import lemmas.E1052Session7a76.Row681.Segment24
import lemmas.E1052Session7a76.Row681.Segment25
import lemmas.E1052Session7a76.Row681.Segment26
import lemmas.E1052Session7a76.Row681.Segment27
import lemmas.E1052Session7a76.Row681.Segment28
import lemmas.E1052Session7a76.Row681.Segment29
import lemmas.E1052Session7a76.Row681.Segment30
import lemmas.E1052Session7a76.Row681.Segment31
import lemmas.E1052Session7a76.Row681.Segment32
import lemmas.E1052Session7a76.Row681.Segment33
import lemmas.E1052Session7a76.Row681.Segment34
import lemmas.E1052Session7a76.Row681.Segment35
import lemmas.E1052Session7a76.Row681.Segment36
import lemmas.E1052Session7a76.Row681.Segment37
import lemmas.E1052Session7a76.Row681.Segment38
import lemmas.E1052Session7a76.Row681.Segment39
import lemmas.E1052Session7a76.Row681.Segment40
import lemmas.E1052Session7a76.Row681.Segment41
import lemmas.E1052Session7a76.Row681.Segment42
import lemmas.E1052Session7a76.Row681.Segment43
import lemmas.E1052Session7a76.Row681.Segment44
import lemmas.E1052Session7a76.Row681.Segment45
import lemmas.E1052Session7a76.Row681.Final
import review.Row681Contract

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
#print axioms E1052Session7a76.Row681.initial
#print axioms E1052Session7a76.Row681.cutoff_exact
#print axioms E1052Session7a76.Row681.segment00
#print axioms E1052Session7a76.Row681.segment01
#print axioms E1052Session7a76.Row681.segment02
#print axioms E1052Session7a76.Row681.segment03
#print axioms E1052Session7a76.Row681.segment04
#print axioms E1052Session7a76.Row681.segment05
#print axioms E1052Session7a76.Row681.segment06
#print axioms E1052Session7a76.Row681.segment07
#print axioms E1052Session7a76.Row681.segment08
#print axioms E1052Session7a76.Row681.segment09
#print axioms E1052Session7a76.Row681.segment10
#print axioms E1052Session7a76.Row681.segment11
#print axioms E1052Session7a76.Row681.segment12
#print axioms E1052Session7a76.Row681.segment13
#print axioms E1052Session7a76.Row681.segment14
#print axioms E1052Session7a76.Row681.segment15
#print axioms E1052Session7a76.Row681.segment16
#print axioms E1052Session7a76.Row681.segment17
#print axioms E1052Session7a76.Row681.segment18
#print axioms E1052Session7a76.Row681.segment19
#print axioms E1052Session7a76.Row681.segment20
#print axioms E1052Session7a76.Row681.segment21
#print axioms E1052Session7a76.Row681.segment22
#print axioms E1052Session7a76.Row681.segment23
#print axioms E1052Session7a76.Row681.segment24
#print axioms E1052Session7a76.Row681.segment25
#print axioms E1052Session7a76.Row681.segment26
#print axioms E1052Session7a76.Row681.segment27
#print axioms E1052Session7a76.Row681.segment28
#print axioms E1052Session7a76.Row681.segment29
#print axioms E1052Session7a76.Row681.segment30
#print axioms E1052Session7a76.Row681.segment31
#print axioms E1052Session7a76.Row681.segment32
#print axioms E1052Session7a76.Row681.segment33
#print axioms E1052Session7a76.Row681.segment34
#print axioms E1052Session7a76.Row681.segment35
#print axioms E1052Session7a76.Row681.segment36
#print axioms E1052Session7a76.Row681.segment37
#print axioms E1052Session7a76.Row681.segment38
#print axioms E1052Session7a76.Row681.segment39
#print axioms E1052Session7a76.Row681.segment40
#print axioms E1052Session7a76.Row681.segment41
#print axioms E1052Session7a76.Row681.segment42
#print axioms E1052Session7a76.Row681.segment43
#print axioms E1052Session7a76.Row681.segment44
#print axioms E1052Session7a76.Row681.segment45
#print axioms E1052Session7a76.Row681.residual_closed
#print axioms E1052Session7a76.Row681.position
#print axioms E1052Session7a76.Row681.accepted
#print axioms E1052Session7a76.Row681.closed
#print axioms E1052Session7a76.Row681Review.position_exact
#print axioms E1052Session7a76.Row681Review.accepted_exact
#print axioms E1052Session7a76.Row681Review.closed_exact
