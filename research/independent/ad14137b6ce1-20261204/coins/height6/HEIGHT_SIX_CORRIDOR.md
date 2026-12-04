# A height-six corridor below twice the first nonbinary coin

This is a paper theorem supported by exact finite arithmetic and an independent
mathematical audit. It is not a Lean proof of the registered MO 489584 root.
The replay receipt is produced only after all 25 finite gates pass.

## Statement

Use the original positive coin system, unique shortest representations, and
unbounded successor gaps. Suppose its initial binary segment ends at B=2^k,
and its first nonbinary denomination is A with B<A<2B. Let f be shortest
payment length. For a positive dyadic Q dividing B, put B/Q=2^s.

For every s≥19, a full progression

    f(N+tQ)≤6  for all nonnegative integers t

is impossible if N≥B and

    N + (2310299/2621440) B < 2A.

The rational coefficient is approximately 0.881309128 and is less than 0.882.
The dimension-specific sufficient rooms in `height6-corridor-receipt.json`
are stronger. No phase restriction on N modulo Q is imposed.

## Inputs and credit

The proof uses the archived w05 rank-step lemma, positive difference
multiplicity at most two, and impossibility of a full rank-at-most-two
progression. Its lower-height inputs are the height-three paper/executable
corridor, the tight four-digit table, and the height-five corridor from commit
`0c85459471dfc82f508c9618e60c389e7eba0c18` of `tharunekam/math-work`.
The restored prerequisite table bytes are kept under `../archive/`.
The independently audited new reduction is in
`../algebra/HEIGHT6_CORE_AUDIT.md`; that audit predates completion of the
finite table and does not itself assert the final theorem.

## Fractional transfer and aligned alternatives

At a tested ray site below 2A, a shortest payment uses at most one coin above
B. Every coin below B is a distinct binary power, because a repeated smaller
power could be carried to its available double. Retain all terms at least B
as a nonempty anchor. If a term below Q occurs, append the least missing
aligned powers until the candidate has seven terms. At most Q,2Q,4Q,8Q,16Q
are appended, of total at most 31Q. The original ray guarantees that this
candidate is not shortest.

Delete least nonanchor digits until the first optimal predecessor. The last
failure gives a ray of height h'≤6 and new step Q'. The rank-step chain fits
below B; the new dimension satisfies s'−h'≥s−5. Its start is at least B and
at most N+(W+30)Q when one tests W sites. If h'=6 then s'≥s+1. At heights
5,4,3 the respective lower bounds are s,s−1,s−2; heights one and two are
already impossible. Thus each stage either drops height or strictly refines
the positive integer dyadic step.

If all W optima are aligned, choose their actual coin above B when present,
and otherwise choose a B. Each remaining payment is a sum of at most five
aligned binary coins. In normalized coordinates the exact relaxed residual
alphabet has size

    M_s = Σ_(i=0)^5 (6−i) binom(s,i).

Indeed it consists of i distinct bits below 2^s and b copies of 2^s with
i+b≤5. Every selected actual center has the phase of N modulo Q.

## Finite exact gates

For each stage, a mask is protected by adjoining its distinct bits in
decreasing order. At its h-th digit, the predecessor has h terms including
the center. The code requires the power chain through 2^h times the digit
to lie below B and the candidate value plus the applicable lower corridor
room to lie strictly inside the chosen reserve. Failure would therefore
give an excluded lower-height ray. Masks of sizes one or two use the global
obstruction. Only a restricted low-bit collection is needed.

The difference between a protected w-bit mask and any ordinary mask of at
most w bits is forbidden between distinct actual centers, in either
orientation. The two representations at the common amount differ because
the larger center is above B and is absent from the other side.

For bins of d consecutive normalized positions and the recorded shift,
let b_i be the maximum number of tested sites that a center in bin i could
cover. This is calculated exactly by sweeping the intervals [−e,W−e) for
all residuals e. If t_i actual centers occupy each bin and D is the set of
forbidden positive differences below d, then

    W ≤ Σ_i b_i t_i,
    Σ_i binom(t_i,2) ≤ K = 2(d−1−|D|).

For each recorded positive integer price p, multiply the first inequality
by 64 and subtract p times the second. The independent per-bin maximum
occurs at t=ceil(64b_i/p), yielding an exact integer upper bound on W.
When K=0 it is simply Σ_i b_i. The saved bound is strictly below W at each
of dimensions 19 through 43. The search's optimization heuristic is not a
proof assumption: the fixed recorded price is replayed directly.

## Terminal tail and total room

For s≥44 take D=(4^11−1)/3=1398101, whose minimum signed binary weight is
eleven. Two residuals of at most five powers cannot differ by D. A window
of D+2M_s²+1 aligned sites would force more than two actual center pairs
at a fixed positive difference. It is therefore impossible. For the
fractional transfer we conservatively charge (D+2M_s²+64)B/2^s, although
the last constant could be 31.

The exact sum of this conservative polynomial tail from dimension 44 is
5172309953253/8796093022208. The largest lower-height reserve there is
135943585834641/1099511627776000. Their sum is
391241164995633/549755813888000, approximately 0.711663533.

For the 25 finite stages the backward recurrence is

    Γ6(s) = (W_s+30)/2^s
             + max(mask reserve, Γ6(s+1), Γ5(s), Γ4(s−1), Γ3(s−2)).

All rooms are nonincreasing with dimension, so a refinement that skips
stages only helps. The exact recurrence gives Γ6(19)=2310299/2621440.
Every inspection and protected comparison stays below 2A. Height drops
terminate by the lower corridors; infinitely many unchanged-height steps
would strictly decrease a positive integer dyadic step. This proves the
stated contradiction.

## Replay and scope

Run `python verify_height6.py` in this directory. It reads the selected
search rows, recomputes the forbidden differences, exact bin weights,
fixed-price bounds, and complete rational room recurrence. The resulting
receipt hashes its code and both lower-height table inputs. The independent
small-domain checks and a second derivation of the terminal rational sum
are in `../algebra/audit_height6_core.py`.

This theorem extends the finite corridor frontier. It does not establish
the all-height startup or show that every first departure generates a ray
meeting the required prefix dimensions. Those remain separate obligations
for the original problem.
