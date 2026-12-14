import PureNumericDefault
import lemmas.H3ResidualF2f3.Composition
import lemmas.H3SegmentedF2f3.Adapter
import lemmas.E1052Session7a76.Row704.Cursors
import lemmas.E1052Session7a76.Row704.Segment00
import lemmas.E1052Session7a76.Row704.Segment01
import lemmas.E1052Session7a76.Row704.Segment02
import lemmas.E1052Session7a76.Row704.Segment03
import lemmas.E1052Session7a76.Row704.Segment04
import lemmas.E1052Session7a76.Row704.Segment05
import lemmas.E1052Session7a76.Row704.Segment06
import lemmas.E1052Session7a76.Row704.Segment07
import lemmas.E1052Session7a76.Row704.Segment08
import lemmas.E1052Session7a76.Row704.Segment09
import lemmas.E1052Session7a76.Row704.Segment10
import lemmas.E1052Session7a76.Row704.Segment11
import lemmas.E1052Session7a76.Row704.Segment12
import lemmas.E1052Session7a76.Row704.Segment13
import lemmas.E1052Session7a76.Row704.Segment14
import lemmas.E1052Session7a76.Row704.Segment15
import lemmas.E1052Session7a76.Row704.Segment16
import lemmas.E1052Session7a76.Row704.Segment17
import lemmas.E1052Session7a76.Row704.Segment18
import lemmas.E1052Session7a76.Row704.Segment19
import lemmas.E1052Session7a76.Row704.Segment20
import lemmas.E1052Session7a76.Row704.Segment21
import lemmas.E1052Session7a76.Row704.Segment22
import lemmas.E1052Session7a76.Row704.Segment23
import lemmas.E1052Session7a76.Row704.Segment24
import lemmas.E1052Session7a76.Row704.Segment25
import lemmas.E1052Session7a76.Row704.Segment26
import lemmas.E1052Session7a76.Row704.Segment27
import lemmas.E1052Session7a76.Row704.Segment28
import lemmas.E1052Session7a76.Row704.Segment29
import lemmas.E1052Session7a76.Row704.Segment30
import lemmas.E1052Session7a76.Row704.Segment31
import lemmas.E1052Session7a76.Row704.Segment32
import lemmas.E1052Session7a76.Row704.Segment33
import lemmas.E1052Session7a76.Row704.Segment34
import lemmas.E1052Session7a76.Row704.Segment35
import lemmas.E1052Session7a76.Row704.Segment36
import lemmas.E1052Session7a76.Row704.Segment37
import lemmas.E1052Session7a76.Row704.Segment38
import lemmas.E1052Session7a76.Row704.Segment39
import lemmas.E1052Session7a76.Row704.Segment40
import lemmas.E1052Session7a76.Row704.Segment41
import lemmas.E1052Session7a76.Row704.Segment42
import lemmas.E1052Session7a76.Row704.Segment43
import lemmas.E1052Session7a76.Row704.Segment44
import lemmas.E1052Session7a76.Row704.Segment45
import lemmas.E1052Session7a76.Row704.Segment46
import lemmas.E1052Session7a76.Row704.Segment47
import lemmas.E1052Session7a76.Row704.Segment48
import lemmas.E1052Session7a76.Row704.Segment49
import lemmas.E1052Session7a76.Row704.Final
import review.Row704Contract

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
#print axioms E1052Session7a76.Row704.initial
#print axioms E1052Session7a76.Row704.cutoff_exact
#print axioms E1052Session7a76.Row704.segment00
#print axioms E1052Session7a76.Row704.segment01
#print axioms E1052Session7a76.Row704.segment02
#print axioms E1052Session7a76.Row704.segment03
#print axioms E1052Session7a76.Row704.segment04
#print axioms E1052Session7a76.Row704.segment05
#print axioms E1052Session7a76.Row704.segment06
#print axioms E1052Session7a76.Row704.segment07
#print axioms E1052Session7a76.Row704.segment08
#print axioms E1052Session7a76.Row704.segment09
#print axioms E1052Session7a76.Row704.segment10
#print axioms E1052Session7a76.Row704.segment11
#print axioms E1052Session7a76.Row704.segment12
#print axioms E1052Session7a76.Row704.segment13
#print axioms E1052Session7a76.Row704.segment14
#print axioms E1052Session7a76.Row704.segment15
#print axioms E1052Session7a76.Row704.segment16
#print axioms E1052Session7a76.Row704.segment17
#print axioms E1052Session7a76.Row704.segment18
#print axioms E1052Session7a76.Row704.segment19
#print axioms E1052Session7a76.Row704.segment20
#print axioms E1052Session7a76.Row704.segment21
#print axioms E1052Session7a76.Row704.segment22
#print axioms E1052Session7a76.Row704.segment23
#print axioms E1052Session7a76.Row704.segment24
#print axioms E1052Session7a76.Row704.segment25
#print axioms E1052Session7a76.Row704.segment26
#print axioms E1052Session7a76.Row704.segment27
#print axioms E1052Session7a76.Row704.segment28
#print axioms E1052Session7a76.Row704.segment29
#print axioms E1052Session7a76.Row704.segment30
#print axioms E1052Session7a76.Row704.segment31
#print axioms E1052Session7a76.Row704.segment32
#print axioms E1052Session7a76.Row704.segment33
#print axioms E1052Session7a76.Row704.segment34
#print axioms E1052Session7a76.Row704.segment35
#print axioms E1052Session7a76.Row704.segment36
#print axioms E1052Session7a76.Row704.segment37
#print axioms E1052Session7a76.Row704.segment38
#print axioms E1052Session7a76.Row704.segment39
#print axioms E1052Session7a76.Row704.segment40
#print axioms E1052Session7a76.Row704.segment41
#print axioms E1052Session7a76.Row704.segment42
#print axioms E1052Session7a76.Row704.segment43
#print axioms E1052Session7a76.Row704.segment44
#print axioms E1052Session7a76.Row704.segment45
#print axioms E1052Session7a76.Row704.segment46
#print axioms E1052Session7a76.Row704.segment47
#print axioms E1052Session7a76.Row704.segment48
#print axioms E1052Session7a76.Row704.segment49
#print axioms E1052Session7a76.Row704.residual_closed
#print axioms E1052Session7a76.Row704.position
#print axioms E1052Session7a76.Row704.accepted
#print axioms E1052Session7a76.Row704.closed
#print axioms E1052Session7a76.Row704Review.position_exact
#print axioms E1052Session7a76.Row704Review.accepted_exact
#print axioms E1052Session7a76.Row704Review.closed_exact
