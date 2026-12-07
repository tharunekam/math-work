# Contiguous one-axis schedules for the 134-square

The record radius60.json binds the original 24 placed tiles in near-134-packed.json. Each of those tiles can change the selected horizontal or vertical origin by at most 60, and the missing tile 21 can start anywhere. Both orientations of every tile are free. A true square packing would supply one such schedule for each projection. Both one-axis problems are impossible inside the stated origin ranges, so any genuine square witness must displace at least one x origin by 61 or more and at least one y origin by 61 or more. The two tiles witnessing these statements can differ.

A scheduled tile contributes its transverse length to every integer column it spans. When intervals expire, the same total transverse length must be restored by previously unused tiles. Origin ranges are fixed, so the program permits an arbitrary right-boundary pattern even when a smaller initial-root bank has survived. The primary implementation additionally tests interval capacity. Unplaced tiles cannot start before enough existing transverse capacity is released. For a test interval, the unavoidable area of an orientation is its height times the smaller overlap attained at the earliest or latest admissible start. Taking the cheaper of the two orientations and summing is a lower bound. It may not exceed the area freed by the already scheduled tiles inside that interval.

The independent program omits these area inequalities. It enumerates every elimination without a node limit inside the bounded origin domains. The primary implementation also recovered 32 exact original schedules on the 16 positive anchor boards when the individual projected starts were held fixed.

contiguous-inventory-partial.json is a separate search of the same 25 labels with unrestricted origins and the proved square boundary margin 16. The three complete budgets leave 5,494 unresolved projected starting patterns out of 22,407. Each of their original oriented tile lists is recorded for continuation. No full event schedule is claimed in this partial result.

Run `node replay.mjs` to check both radius exclusions.
