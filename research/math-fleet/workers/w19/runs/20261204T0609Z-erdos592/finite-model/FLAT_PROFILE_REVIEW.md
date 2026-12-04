# Independent review of the all-length constant-Y constructions

Reviewer: `upstream_audit`, working on the general-Y and unequal-profile side of the w19 investigation. This records an independent mathematical and source review. The source owner retains the executable receipts.

Reviewed sources:

- `flat-y/flat_one.py`, SHA-256 `7f1c6555b844accb152db08b667e3e14cc592e2d3b9ab2c64576cf95583d38b6`.
- `flat-y/five_phase_general.py`, SHA-256 `99ad5e88eebb76028ab1ecd4aac4589d5048e7c1d6b8787d05b94901d9c4934a`.
- `flat-y/flat_three.py`, SHA-256 `a8a1bd5db58878431dbf43750870f2fca90acdb6e182627f7eb0c8dace82a1a9`; its branch exhaustion was checked against the constructions below.

## Constant-one construction

For positive heights at most three, failure of S at the first maximum forces the maximum to be three, the first height to be one, and a two before the first three. Failure of U at the last maximum forces the last height to be one and a two after the last three. Thus the choice a=first two, q=first three, s=last maximum of the suffix after q is defined and satisfies `1<=a<q<s<=m-2`.

The four required A interval maxima are exact: one on X[:a], two on X[1:q], three on X[a+1:s], and X[s] on X[q+1:]. The third interval contains q; the last equality is the definition of s. These match the four horizontal/vertical host phases in the code.

The initial BC prefix leaves precisely two B cuts and one C cut. H1 closes the penultimate B gap, whose actual height was supplied before the AB-Y span began. The end of V2 makes C's last BC cut also its AC cut q. The end of H3 closes B's final BC gap, of height one. V4 exhausts AC; only then does the model permit C to finish and release AB's remaining suffix. All C gaps and all gaps between B's AB marks are one.

There is no implicit early-finish shortcut before AC and BC are both terminal. The remaining AB tail is an intentional part of the construction, consistent with the separately certified failures of universal no-early-C normal forms.

## Generalized five phases

The added BC middle loop is legal because AB is waiting for B and AC is waiting for C. Thus C/B can alternate BC without moving A. The B gaps in this loop are X[p+1:t], bounded by h; B's next AB mark supplies h and closes the pending AB interval exactly. C's gaps remain h.

H3 closes the selected BC-X gap X[t]=h. After V4 exhausts AC, the remaining BC suffix runs inside another pending B AB-Y interval; its X gaps are bounded by h by the stated suffix condition. Once BC finishes, C may finish and AB completes. These insertions preserve all four A interval identities.

For the hard h=2 case, choosing p as the last three and t as the last two is valid because a two exists after the last three and the final height is one. Therefore p<t<m, X[p]=3>=2, X[t]=2, and every X gap after p is at most two. For h=1, the penultimate/final-gap choice gives the original construction.

The generic lemma assumes positive X heights, as befits a prescribed LCA profile. The height-three wrapper explicitly enforces X in {1,2,3}.

## Exhaustion of the constant-Y height-three cases

The wrapper correctly separates:

1. A single X gap, handled by S(0).
2. max(X)<=h, handled by an adjacent Middle-Nest host (with the dual at the final position).
3. h=1, handled by the constant-one proof.
4. h=2 and max(X)=3. Finish-tail nesting applies when the first-max prefix fits A's first gap. Otherwise the direct finish-prefix U construction applies when the last-max suffix fits A's last gap. Failure of both forces precisely the endpoint/intermediate facts required by the generalized five phases.

The direct prefix constructor was independently developed and checked in `frontier/general_y_prefix.py`; it does not rely on an unjustified time reversal of finish permissions.

## Scope accepted by this review

The packet supplies an ordinary constructive proof, valid for all finite lengths, that a common height-three X profile and a constant Y profile have a compatible synchronous event schedule. The constructors do not search for a target schedule. The source review found no indexing, clock, or interval-maximum defect.

This review does not identify a Lean kernel proof of the whole scheduling theorem. It also does not extend constant Y to a profile with the same global maximum but smaller internal gaps: replacing those smaller gaps by h can violate their exact LCA constraints. Shared-header causality, adaptive Architect choices, arbitrary Y profiles, and the transfinite Erdős 592 classification remain separate obligations.
