# Run10: rejected quadratic-level candidate

Source:9998f213b49f3eecf10db553941975dfe1a8abb9.
Run:https://github.com/tharunekam/math-work/actions/runs/47416152137
Job:145332279953.

The canonical dependency built cleanly. Lean rejected one product-negation conversion in same_nonzero_level_det_zero; four declarations or descendants carried recovery sorryAx and were correctly rejected. Seven warnings identified three unreachable ring tails and one deprecated push_neg invocation. The full failed receipt and raw logs are retained.

The next source revision uses an explicit pair equality followed by Prod.ext with Prod.fst_neg/Prod.snd_neg, removes those ring tails and uses push Not. It also adds the canonical Euclidean Gram-cloud bridge. Neither pending extension is accepted until the new run succeeds. The prior80-declaration run9 receipt remains authoritative. Exact root proof remains unresolved.
