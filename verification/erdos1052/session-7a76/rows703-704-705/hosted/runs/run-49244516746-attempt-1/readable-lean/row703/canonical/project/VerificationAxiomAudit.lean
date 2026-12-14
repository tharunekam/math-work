import PureNumericDefault
import lemmas.H3ResidualF2f3.Composition
import lemmas.H3SegmentedF2f3.Adapter
import lemmas.E1052Session7a76.Row703.Cursors
import lemmas.E1052Session7a76.Row703.Segment00
import lemmas.E1052Session7a76.Row703.Segment01
import lemmas.E1052Session7a76.Row703.Segment02
import lemmas.E1052Session7a76.Row703.Segment03
import lemmas.E1052Session7a76.Row703.Segment04
import lemmas.E1052Session7a76.Row703.Segment05
import lemmas.E1052Session7a76.Row703.Segment06
import lemmas.E1052Session7a76.Row703.Segment07
import lemmas.E1052Session7a76.Row703.Segment08
import lemmas.E1052Session7a76.Row703.Segment09
import lemmas.E1052Session7a76.Row703.Segment10
import lemmas.E1052Session7a76.Row703.Segment11
import lemmas.E1052Session7a76.Row703.Segment12
import lemmas.E1052Session7a76.Row703.Segment13
import lemmas.E1052Session7a76.Row703.Segment14
import lemmas.E1052Session7a76.Row703.Segment15
import lemmas.E1052Session7a76.Row703.Segment16
import lemmas.E1052Session7a76.Row703.Segment17
import lemmas.E1052Session7a76.Row703.Segment18
import lemmas.E1052Session7a76.Row703.Segment19
import lemmas.E1052Session7a76.Row703.Segment20
import lemmas.E1052Session7a76.Row703.Segment21
import lemmas.E1052Session7a76.Row703.Segment22
import lemmas.E1052Session7a76.Row703.Segment23
import lemmas.E1052Session7a76.Row703.Segment24
import lemmas.E1052Session7a76.Row703.Segment25
import lemmas.E1052Session7a76.Row703.Segment26
import lemmas.E1052Session7a76.Row703.Segment27
import lemmas.E1052Session7a76.Row703.Segment28
import lemmas.E1052Session7a76.Row703.Segment29
import lemmas.E1052Session7a76.Row703.Segment30
import lemmas.E1052Session7a76.Row703.Segment31
import lemmas.E1052Session7a76.Row703.Segment32
import lemmas.E1052Session7a76.Row703.Segment33
import lemmas.E1052Session7a76.Row703.Segment34
import lemmas.E1052Session7a76.Row703.Segment35
import lemmas.E1052Session7a76.Row703.Segment36
import lemmas.E1052Session7a76.Row703.Segment37
import lemmas.E1052Session7a76.Row703.Segment38
import lemmas.E1052Session7a76.Row703.Segment39
import lemmas.E1052Session7a76.Row703.Segment40
import lemmas.E1052Session7a76.Row703.Segment41
import lemmas.E1052Session7a76.Row703.Segment42
import lemmas.E1052Session7a76.Row703.Segment43
import lemmas.E1052Session7a76.Row703.Segment44
import lemmas.E1052Session7a76.Row703.Segment45
import lemmas.E1052Session7a76.Row703.Segment46
import lemmas.E1052Session7a76.Row703.Segment47
import lemmas.E1052Session7a76.Row703.Segment48
import lemmas.E1052Session7a76.Row703.Segment49
import lemmas.E1052Session7a76.Row703.Final
import review.Row703Contract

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
#print axioms E1052Session7a76.Row703.initial
#print axioms E1052Session7a76.Row703.cutoff_exact
#print axioms E1052Session7a76.Row703.segment00
#print axioms E1052Session7a76.Row703.segment01
#print axioms E1052Session7a76.Row703.segment02
#print axioms E1052Session7a76.Row703.segment03
#print axioms E1052Session7a76.Row703.segment04
#print axioms E1052Session7a76.Row703.segment05
#print axioms E1052Session7a76.Row703.segment06
#print axioms E1052Session7a76.Row703.segment07
#print axioms E1052Session7a76.Row703.segment08
#print axioms E1052Session7a76.Row703.segment09
#print axioms E1052Session7a76.Row703.segment10
#print axioms E1052Session7a76.Row703.segment11
#print axioms E1052Session7a76.Row703.segment12
#print axioms E1052Session7a76.Row703.segment13
#print axioms E1052Session7a76.Row703.segment14
#print axioms E1052Session7a76.Row703.segment15
#print axioms E1052Session7a76.Row703.segment16
#print axioms E1052Session7a76.Row703.segment17
#print axioms E1052Session7a76.Row703.segment18
#print axioms E1052Session7a76.Row703.segment19
#print axioms E1052Session7a76.Row703.segment20
#print axioms E1052Session7a76.Row703.segment21
#print axioms E1052Session7a76.Row703.segment22
#print axioms E1052Session7a76.Row703.segment23
#print axioms E1052Session7a76.Row703.segment24
#print axioms E1052Session7a76.Row703.segment25
#print axioms E1052Session7a76.Row703.segment26
#print axioms E1052Session7a76.Row703.segment27
#print axioms E1052Session7a76.Row703.segment28
#print axioms E1052Session7a76.Row703.segment29
#print axioms E1052Session7a76.Row703.segment30
#print axioms E1052Session7a76.Row703.segment31
#print axioms E1052Session7a76.Row703.segment32
#print axioms E1052Session7a76.Row703.segment33
#print axioms E1052Session7a76.Row703.segment34
#print axioms E1052Session7a76.Row703.segment35
#print axioms E1052Session7a76.Row703.segment36
#print axioms E1052Session7a76.Row703.segment37
#print axioms E1052Session7a76.Row703.segment38
#print axioms E1052Session7a76.Row703.segment39
#print axioms E1052Session7a76.Row703.segment40
#print axioms E1052Session7a76.Row703.segment41
#print axioms E1052Session7a76.Row703.segment42
#print axioms E1052Session7a76.Row703.segment43
#print axioms E1052Session7a76.Row703.segment44
#print axioms E1052Session7a76.Row703.segment45
#print axioms E1052Session7a76.Row703.segment46
#print axioms E1052Session7a76.Row703.segment47
#print axioms E1052Session7a76.Row703.segment48
#print axioms E1052Session7a76.Row703.segment49
#print axioms E1052Session7a76.Row703.residual_closed
#print axioms E1052Session7a76.Row703.position
#print axioms E1052Session7a76.Row703.accepted
#print axioms E1052Session7a76.Row703.closed
#print axioms E1052Session7a76.Row703Review.position_exact
#print axioms E1052Session7a76.Row703Review.accepted_exact
#print axioms E1052Session7a76.Row703Review.closed_exact
