import lemmas.E1052Session7a76.Row646.Segment17A
import lemmas.E1052Session7a76.Row646.Segment17B

/-!
Exact row646 split of the concretely failed original segment17.
Session: sess-20261214-0603-7a76.
Original search, numeric certificates, residual interface and adapter retain
their existing authorship. The midpoint is untrusted literal data; both
transitions require exact decide +kernel certificates of the full cursor.
-/

namespace E1052Session7a76.Row646

open H3SegmentedF2f3

theorem segment17 : rowResidual cursor17 = rowResidual cursor18 := by
  calc
    rowResidual cursor17 = rowResidual cursor17mid :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 6553 53 .sixHoles
        72057594037927936 16 cursor17 cursor17mid segment17a
    _ = rowResidual cursor18 :=
      checkSegment_preserves_residual WitegSingleExceptions.filter 6553 53 .sixHoles
        72057594037927936 16 cursor17mid cursor18 segment17b

end E1052Session7a76.Row646
