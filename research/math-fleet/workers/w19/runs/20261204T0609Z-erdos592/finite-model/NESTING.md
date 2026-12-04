# Explicit nesting families and necessary rejection witnesses

The prior public HeightThreeGame notes mention S(q), U(p), Middle-Nest, and its dual without giving their full static formulas. This note reconstructs those four families as explicit arbitrary-length schedules. It claims neither a new attribution for the families nor completeness at height three. `nesting_templates.py` constructs every schedule directly, without search.

Let X=(X[0],...,X[m-1]) and Y=(Y[0],...,Y[m-2]), where m>=1 and every entry is a positive height. Every pair has m+1 first-owner cuts and m second-owner cuts. The maximum of an empty sequence is interpreted as zero.

## S(q): finish BC, then nest the AC tail

For 0<=q<m, the following three conditions are sufficient:

1. `max X[:q] <= X[0]`.
2. `max X[1:] <= X[q]`.
3. `max Y[:q] <= X[m-1]`.

**Construction.** A starts with one cut shared by AB and AC. Run BC up to its penultimate B cut and final C cut; make that final C cut also C's first AC cut. B begins its AB-marked sequence inside its final BC first-owner gap. Alternate AB until A's q-th AB cut, which is also A's second AC cut when q>0. At B's q-th AB cut, make its final BC cut too. BC has now exhausted its cuts.

Complete AC while holding AB inside gap X[q]. Its final A cut also advances AB. C can then finish, and the remaining AB suffix runs with both other games plain. When q=0, the initial A cut is already the start of the host gap, and the entire AC copy is nested there.

**Height verification.** A's AB prefix lies inside AC's first gap and has maximum X[0] by condition 1. The remaining AC copy lies inside AB gap X[q] and has maximum X[q] by condition 2. B's Y prefix lies inside its last X gap; starting that interval with a gap X[m-1] and using condition 3 preserves exactly that maximum. C glues its two copies of Y at one shared endpoint, so it introduces no cross-profile height constraint. The q=0 endpoint case uses no Y-prefix interval.

## U(p): begin BC, then finish its suffix

For 0<=p<m, the reversed conditions are sufficient:

1. `max X[p+1:] <= X[m-1]`.
2. `max X[:-1] <= X[p]`.
3. `max Y[p:] <= X[0]`.

**Construction.** Run the AB prefix to A's p-th cut and start AC there. B's p-th AB cut is its first BC cut. If p<m-1, AB gap X[p] hosts AC up to its penultimate A cut. C's last AC cut is also its first BC cut. AC's final gap then hosts the remaining AB suffix, ending with A's two final cuts shared. Finally BC runs to completion.

If p=m-1, the last AB gap hosts the entire AC copy instead. This is the familiar last-gap-dominating case.

**Height verification.** Conditions 1 and 2 check the two nested intervals of A. B's Y suffix is contained in its first X gap; after AB finishes, the next B event supplies a gap X[0], so condition 3 gives the exact first-X maximum. C again glues the two copies of Y at a shared endpoint. All later BC gaps are read directly from X and Y.

## Middle nesting and its dual

Write M=max(X). If X[q]=M and either adjacent Y gap exists and is at least M, a schedule exists:

- `q<m-1` and `Y[q]>=M`; or
- `q>0` and `Y[q-1]>=M`.

For the first case, run the AB prefix to q and start AC and BC at A's and B's q-th AB cuts. AB gap X[q] hosts the entire AC copy. C glues the last AC cut to its first BC cut. AB gap Y[q] of B then hosts the full BC copy, after which AB finishes. If Y[q]>M, the closing AB leaf supplies a final gap Y[q] after B's X marks have finished, giving the exact required height without changing X.

For the dual case, run AB to A's q-th cut and start AC there. Start B's BC copy with a separate gap Y[q-1] after B's preceding AB cut. Run BC completely within that B interval; its last C cut is also its first AC cut, and its last B cut also closes the AB gap. Then complete AC inside A's host gap X[q], finish C, and finish AB. The extra initial B gap handles strict inequality Y[q-1]>M.

At height three, these include every top X gap aligned with a top Y gap on either side, as described in the prior online analysis. They do not supply a top gap when no such alignment exists.

## A precise obstruction-witness disjunction

Suppose a common profile admits no successful synchronous schedule. Then none of the sufficient conditions above can hold.

Let M=max(X), q the first position of M, and p the last position of M. Endpoint domination would give S(0) or U(m-1), so

`X[0] < M` and `X[m-1] < M`.

Failure of S(q) gives at least one of:

- An intermediate X height r before q with `X[0] < r < M`.
- A Y height before q strictly greater than X[m-1].

Failure of U(p) gives at least one of:

- An intermediate X height s after p with `X[m-1] < s < M`.
- A Y height at or after p strictly greater than X[0].

Moreover every adjacent Y gap at any maximum-X position must be below M, by Middle-Nest. These are genuine necessary conditions for a rejected profile, valid at every finite height and every length.

They do **not** yet force four strict heights. For instance X=(1,2,3,2,1), Y constantly 1 satisfies the intermediate-height alternatives on both sides and has no aligned top Y gap, yet has other successful schedules. A complete reordering theorem must exploit additional equal-height structure in that case.

## A conditional four-height theorem

If Y is nonempty, `max(Y)<X[0]`, and `max(Y)<=X[m-1]`, rejection would force four strictly ordered heights. Indeed the Y alternative in S(q)'s disjunction is impossible, so some r satisfies X[0]<r<M; any Y height h then gives

`h < X[0] < r < M`.

The dual statement holds with the two X endpoints exchanged. In particular, at most three distinct prescribed heights together with these endpoint inequalities guarantee a schedule. This proves an arbitrary-length uniform subclass. It is a conditional four-level obstruction argument, not the unproved unconditional normal form.

For Y empty, m=1 and S(0) applies directly.

## Implementation verification

The implementation reconstructs all valid S/U certificates for profiles with two through four X cuts at height three. At four cuts, these formulas cover exactly 230 of 243 profiles, agreeing with the prior reported count. Middle-Nest adds twelve, leaving X=(1,3,1), Y=(2,2), which other known templates solve. Every constructed word is independently checked for turn legality, finish permissions, cut counts, and all six height profiles. No target schedule search is used.

The profile-count calculation validates the implementation of these formulas. The constructions and interval arguments above establish their arbitrary-length scope. No Lean kernel proof of these template constructors is asserted here.
