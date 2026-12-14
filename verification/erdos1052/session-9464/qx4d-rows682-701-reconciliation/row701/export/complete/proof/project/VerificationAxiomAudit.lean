import PureNumericDefault
import lemmas.H3ResidualF2f3.Composition
import lemmas.H3SegmentedF2f3.Adapter
import lemmas.E1052SessionQx4d.Row701.Cursors
import lemmas.E1052SessionQx4d.Row701.Segment00
import lemmas.E1052SessionQx4d.Row701.Segment01
import lemmas.E1052SessionQx4d.Row701.Segment02
import lemmas.E1052SessionQx4d.Row701.Segment03
import lemmas.E1052SessionQx4d.Row701.Segment04
import lemmas.E1052SessionQx4d.Row701.Segment05
import lemmas.E1052SessionQx4d.Row701.Segment06
import lemmas.E1052SessionQx4d.Row701.Segment07
import lemmas.E1052SessionQx4d.Row701.Segment08
import lemmas.E1052SessionQx4d.Row701.Segment09
import lemmas.E1052SessionQx4d.Row701.Segment10
import lemmas.E1052SessionQx4d.Row701.Segment11
import lemmas.E1052SessionQx4d.Row701.Segment12
import lemmas.E1052SessionQx4d.Row701.Segment13
import lemmas.E1052SessionQx4d.Row701.Segment14
import lemmas.E1052SessionQx4d.Row701.Segment15
import lemmas.E1052SessionQx4d.Row701.Segment16
import lemmas.E1052SessionQx4d.Row701.Segment17
import lemmas.E1052SessionQx4d.Row701.Segment18
import lemmas.E1052SessionQx4d.Row701.Segment19
import lemmas.E1052SessionQx4d.Row701.Segment20
import lemmas.E1052SessionQx4d.Row701.Segment21
import lemmas.E1052SessionQx4d.Row701.Segment22
import lemmas.E1052SessionQx4d.Row701.Segment23
import lemmas.E1052SessionQx4d.Row701.Segment24
import lemmas.E1052SessionQx4d.Row701.Final
import Row701Contract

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
#print axioms E1052SessionQx4d.Row701.initial
#print axioms E1052SessionQx4d.Row701.cutoff_exact
#print axioms E1052SessionQx4d.Row701.segment00
#print axioms E1052SessionQx4d.Row701.segment01
#print axioms E1052SessionQx4d.Row701.segment02
#print axioms E1052SessionQx4d.Row701.segment03
#print axioms E1052SessionQx4d.Row701.segment04
#print axioms E1052SessionQx4d.Row701.segment05
#print axioms E1052SessionQx4d.Row701.segment06
#print axioms E1052SessionQx4d.Row701.segment07
#print axioms E1052SessionQx4d.Row701.segment08
#print axioms E1052SessionQx4d.Row701.segment09
#print axioms E1052SessionQx4d.Row701.segment10
#print axioms E1052SessionQx4d.Row701.segment11
#print axioms E1052SessionQx4d.Row701.segment12
#print axioms E1052SessionQx4d.Row701.segment13
#print axioms E1052SessionQx4d.Row701.segment14
#print axioms E1052SessionQx4d.Row701.segment15
#print axioms E1052SessionQx4d.Row701.segment16
#print axioms E1052SessionQx4d.Row701.segment17
#print axioms E1052SessionQx4d.Row701.segment18
#print axioms E1052SessionQx4d.Row701.segment19
#print axioms E1052SessionQx4d.Row701.segment20
#print axioms E1052SessionQx4d.Row701.segment21
#print axioms E1052SessionQx4d.Row701.segment22
#print axioms E1052SessionQx4d.Row701.segment23
#print axioms E1052SessionQx4d.Row701.segment24
#print axioms E1052SessionQx4d.Row701.residual_closed
#print axioms E1052SessionQx4d.Row701.position
#print axioms E1052SessionQx4d.Row701.accepted
#print axioms E1052SessionQx4d.Row701.closed
#print axioms E1052SessionQx4d.Row701Review.position_exact
#print axioms E1052SessionQx4d.Row701Review.accepted_exact
#print axioms E1052SessionQx4d.Row701Review.closed_exact
