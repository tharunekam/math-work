# Source-fidelity review of the Lean structured-index arithmetic

## Verdict

**The six statements faithfully formalize the numerical bounds they claim.** They match the corrected arithmetic in `structured-filter-audit.md` and cover arbitrary natural-number origins and degrees under their displayed assumptions. I found no mismatch caused by natural-number subtraction, alignment, the degree-63 threshold, or the conditional residual-degree bound.

This is a read-only source and compilation-record review. I did not recompile the file. The supplied receipt reports successful compilation with Lean 4.33.1; the source and log hashes match that receipt. The complete structured-filter proof is not formalized by this file.

## Exact files reviewed

All three original files are in `/workspace/scratch/7200d40d1004/shallit-complementary-review/algebra/`; byte-identical reviewed snapshots are retained in this review's `source-snapshots/` directory.

| File | SHA-256 |
|---|---|
| `StructuredIndexAudit.lean` | `ab68fc0fbf568a7345f139a1bf6d0d4607705c70d33d4165a354bf0027dde19a` |
| `StructuredIndexAudit-receipt.json` | `a7b7334f07b71ee77e4373b7580d4c6c3742dcff25c3023b53f45475e826989d` |
| `StructuredIndexAudit.log` | `73a74aee20c56453b87ecae22f152b071a7785afa085620daf0a94cd365dda5e` |

The receipt names compiler version 4.33.1, compiler commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`, and exit code zero, without timeout. It records pinned formal-conjectures and mathlib revisions, while this proof source imports `Std.Tactic`. Those execution metadata were reviewed as supplied; they were not independently regenerated in this source-fidelity review.

## Mapping of the statements to the mathematical audit

Use the mathematical notation `e=s+r`, `L=floor((d-3r+1-b)/4)`, and `delta=e-L`.

| Lean statement | What it proves | Correspondence and scope |
|---|---|---|
| `alignment` | `b<=3` and `(k+b) mod 4=0`, for `b=4*((k+3)/4)-k` | This is the exact nonnegative alignment offset for every `k`, including zero and all four residues. |
| `large_degree_bounds` | `16<=e`, `L<=e`, `e<=L+5`, and `3*(e-L)<e` | These give a valid deficit `0<=delta<=5` and the strict inequality needed in the common-displacement overlap argument. |
| `deficit_by_remainder_degree` | For `r=0,1,2,3`, respectively `delta<=1`, `delta=2`, `delta<=4`, `delta=5` | These are the exact uniform bounds used to obtain the period cutoff. They are weaker than the full residue table in the prose audit, but sufficient. |
| `period_at_least_sixteen` | `tau>=16` from `2u<=delta` and `tau+u=e` | This checks the degree-63 cutoff once the combinatorial duplicate argument supplies the displayed hypotheses. It does not prove that argument or the existence of `tau`. |
| `residual_degree_bound` | `4u-3r<=2` provided `3r<=4u` | This is precisely the nonnegative branch `h=4u-3r>=0` of the residual recurrence degree. |
| `periodic_zero_count` | `d-5<=d+1-a-b` and `12<d+1-a-b` for `a,b<=3`, `d>=63` | This checks the numerical margin in the exact consecutive-output count. It does not prove that a sequence has those zero values. |

All degree-dependent statements quantify arbitrary `b<=3`, which is stronger than restricting `b` to the actual offset arising from a chosen `k`. Applying `alignment` supplies that bound for every starting index.

## Natural-number subtraction is faithful in this range

Lean's `Nat` subtraction truncates at zero. This introduces no mismatch here:

- From `d>=63`, `r<=3`, and `b<=3`, one has `d-3r>=54` and `d-3r+1-b>=52`. Thus the definition of `parentRows` agrees with the ordinary integer expression followed by floor division by four.
- The theorem `large_degree_bounds` includes `L<=e`, so the deficit `e-L` is the ordinary nonnegative difference.
- `alignmentOffset` agrees with `4*ceil(k/4)-k`, since `ceil(k/4)=(k+3)/4` for natural `k`, and the rounded-up multiple is at least `k`.
- The hypothesis `3r<=4u` explicitly excludes a negative residual degree before using natural subtraction for `4u-3r`. The negative-degree contradiction in the paper argument is outside this theorem's scope.
- Since `d+1>=64` and `a+b<=6`, the expression `d+1-a-b` is never truncated. It is the intended integer count.

The file does not explicitly formalize the equation defining the leftover `a`, the interval identity `K=[k+b,k+2d-a]`, or the fact that this interval yields `d+1-a-b` consecutive zeroes. Those remain part of the prose proof. The numerical theorem is valid for any `a,b<=3`, so it applies once those facts are supplied.

## Axiom and compilation-record review

The source contains six theorem proofs using `omega` after unfolding the displayed definitions, and contains no `sorry`, `admit`, or added axiom declaration. The supplied log reports dependencies drawn only from the permitted list:

`propext`, `Classical.choice`, `Quot.sound`.

The period and residual-degree lemmas report only `propext` and `Quot.sound`; the others also report `Classical.choice`. No `sorryAx` or additional axiom appears in the reported lists.

The sole logged warning concerns an explicitly unreferenced hypothesis name `hr` in the remainder-degree theorem. Its conditional conclusions already specialize `r` to each value from zero through three, so redundancy of that hypothesis is consistent with the statement and presents no soundness issue. The receipt's note about correcting its scope label after compilation does not change the bound source/log pair, whose hashes were checked directly.

## Accurate description of the achievement

The supported description is:

> Six unbounded natural-number arithmetic lemmas used in the conditional structured-filter argument have a successful Lean compilation record; an independent source-fidelity review confirms that their statements match the claimed numerical bounds.

The file does not define the substitution sequence, its factor language, the joint indicator matrix, a scalar Hankel matrix, a filter polynomial, Fourier support, or recurrence propagation. It does not prove overlap-freeness, the joint duplicate theorem, the deficient-period finite base, a structured-filter exclusion theorem, or the unrestricted nonvanishing conjecture. These exclusions are scope boundaries, not defects in the six arithmetic statements.
