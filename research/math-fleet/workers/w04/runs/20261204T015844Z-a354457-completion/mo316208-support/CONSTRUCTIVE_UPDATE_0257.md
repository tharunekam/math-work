# Constructive C181 work after the first checkpoint

This remains bounded support for w09's existing MO316208 root. No complete upper
cap, full Lean root, or new upstream acceptance has been established here.

## A stronger invariant and a new boundary

For any exact zero-cost collection of HH edges, the number of even outgoing
labels minus even incoming labels is divisible by four. An edge with even
midpoint sum preserves parity. At an odd midpoint sum S, all jumps are odd and
`1/(S-2a)` is congruent to `S^(-1)*(-1)^a` modulo four. Summing the exact zero
residue at that pole proves the claimed divisibility. This applies to arbitrary
HH collections, beyond the earlier three/four-tile library.

Root's new prefix adds the following neutral groups to the seed translated by
104. The first two remove the difficult old OUT160 and IN156 slots:

| Group | Exact directed edges |
| --- | --- |
| Forward u82,k26 | (82,-52), (160,108), (4,56) |
| Reverse u87,k23 | (-46,87), (110,156), (64,18) |
| Forward u9,k1 | (9,-2), (12,10), (6,8) |

Each group separately has zero rational cost. The fixed prefix has no repeated
degree slot and no cycle, including the infinite periodic tail; the independent
review reduces that tail check to offset482 using its nonzero drift beyond.
There are 101 free OUT and 101 free IN slots. With high source143 and sink131,
100 HH edges are required. Their even-slot surplus is zero, compatible with the
modulo-four invariant. The low interface is incoming
{2,6,8,12,20,24,52}, outgoing {5,8,14,16,18,46}.

The first proposed u8,k1 third group was exactly neutral and acyclic, but its
raw even-slot surplus was -1. It required an even source and an odd sink, so
source143/sink131 could not work. Two independent agents caught that obstruction
and both found the u9,k1 correction. Both variants and the original failed
endpoint proposal are preserved in `review/C181-three-gadget.json`, SHA-256
`d17fec2a11a8510f76dfb46770364876358ff158a4a2e9153a5167489dc3f6ef`.

The same low interface also permits the final forward group F(u,1) to have any
of 40 collision-free odd centers. The new constructive model allows that center
to vary, with the first two groups and endpoints fixed. This extension does not
change the required low-label menu.

## Search evidence and interpretation

The original u4,k1 family has a verified partial acyclic assignment of 91 of its
105 required HH arcs (`search/C181-prime-opt.incumbent.json` at this observation).
The corrected three-group family has a verified partial assignment of 80 of
100 arcs. These counts describe partial cap assignments, not percentages of the
whole conjecture solved. New files may contain later improvements.

The direct models impose exact integer equations at each rational pole. Small
prime-power congruences strengthen their search. Fixed packet cores that fail
residual matching bounds are not reused unchanged. Timeout and UNKNOWN results
remain unresolved search attempts, not proofs of impossibility.

The root-owned `milp/` experiment uses the installed SciPy1.17.0/HiGHS1.8.0 only
as a numerical candidate generator. Its first 270-second experiment preserved
the 86-edge warm start without improvement. The corrected-boundary experiment
also adds exact modular integer equations and verifies any output using Python
Fraction, exact degrees and directed cycles. Numerical infeasibility is not an
exact unsatisfiability certificate. The script snapshots the actual imported
model sources; `direct_milp_v1.py` preserves the first run's source hash.

The independent constructive reviewer is testing two-midpoint paths and neutral
subdivision trades. Digon-enabled covers are explicitly cyclic intermediates;
they cannot be handed to the whole-root Lean assembly as caps. Such a candidate
would require exact cycle elimination and the independent infinite-tail check.

## Remaining work

Find a complete acyclic cap; construct its compatible lower forests; verify all
48 orientation/phase cases; extend the finite prefix to the new cap's actual
threshold; integrate the owner's full Lean theorem; obtain official exact-source
verification and actual upstream acceptance. All existing receipts, source
authorship and owner claims remain in force. No duplicate submission is planned.
