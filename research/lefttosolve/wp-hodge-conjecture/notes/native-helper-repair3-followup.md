# Follow-up to native helper repair 3

Source 316210a6e6f038e5f69588cdc6906454019d24a7, run 48192545989 job 148034420005, repair 3 raw blob d52067746e7f87e46873015488ba6265ef166457. Four of the five previous repairs now pass in this replay; PrismTransport progresses from the distributivity equality to a later simp_rw failure. These are subsequent repairs of actual compiler diagnostics, not native verdicts.

- PrismTransport: retain the successful signed_comp step; replace the failing simplifier with a typed congrArg on each signed summand, then on the finite sum and negation. The pointwise composite of the inclusion-index equality with ι_degreeIso identifies each transported summand.
- BernsteinConvergence: explicitly apply add_le_add to reflexivity of ε and the tail inequality; this preserves the correct order of summands without relying on argument orientation of add_le_add_left.
- AffineStokes: specify the constant real dependent family for Fin.insertNth, as already used in the accepted SimplexSlice module. This is the same upper facet parametrization; no change to the integral or sign.
- CircleWeights: use the explicit NNReal type for norm coercion instead of notation not available in this module.

Old source blobs:
- W863PrismTransport.lean: 8bb1fab0ca240036068eb1634b42159df169362c
- W863BernsteinConvergence.lean: 814107fd154f0c5cd2f4dcc4974059945170cbd0
- W863AffineStokes.lean: e22509e3814c4cebafc8f0c2a21aea7946a29006
- W863CircleWeights.lean: fbd5d10e34ecf40bcfc2465f3bc668faa0abb475

No checker or public statement changes. Full native replay required. Existing queued jobs belong to the earlier five-repair source; new source must not inherit their verdicts. Local Lean/Lake/Elan absent and git DNS unavailable, so none of these four edits has yet been reproduced with the native checker. Other repair-3 failures remain open.
