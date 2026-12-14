import E128SessionB74a.GPath.Cell

/-!
# Real soundness of the original GPath cover tree

Session sess-20261214-0559-b74a.
This theorem interprets the unchanged GPathKernel.Cover supplied by W9061605.
The original W9061604 certificate/search, W160 transport, W17 rounding, and
graph-author attribution are preserved. No concrete cover certificate or
registered donor endpoint is asserted by this generic support module.
-/

set_option autoImplicit false

noncomputable section

namespace E128SessionB74a.GPath

/-- Every original cover proves the same half-mass energy bound on its rows. -/
theorem cover_sound (rows : List GPathKernel.Row) (hc : GPathKernel.Cover rows)
    (w : W) (hw : ∀ i, 0 ≤ w i) (hr : RowsHold rows w) : Good w := by
  revert hr
  induction hc with
  | @terminal rows c h =>
      intro hr
      exact checked_cell_sound rows c w h hw hr
  | @split rows a _hlen _ge _le ihge ihle =>
      intro hr
      by_cases hrow : 0 ≤ evalRow a w
      · exact ihge (rowsHold_append_singleton rows a w hr hrow)
      · apply ihle
        apply rowsHold_append_singleton rows (a.map Int.neg) w hr
        rw [evalRow_map_neg]
        exact neg_nonneg.mpr (le_of_lt (lt_of_not_ge hrow))

end E128SessionB74a.GPath
