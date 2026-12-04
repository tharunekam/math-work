# Checkpoint thirteen: stronger height exclusion and exact descent witnesses

**JSP-000550 / Erdos 677 remains unsolved.** No complete Justin submission,
organizer acceptance, prize award or original-solution upstream merge is
recorded. All 28 prior kernel-checked Lean research files are retained.
The mathematical results in this checkpoint are not end-to-end Lean proofs.

## A larger range of heights is excluded

There are absolute d,rho>0 and C>1 such that, for sufficiently large k,
every disjoint pair with

    log m <= d*(log k)^(3/2)/sqrt(log log k)

has at least rho*k/log k primes in (k,Ck] dividing a later entry and no
earlier entry. Thus even one-way prime-support containment is impossible
in this range. The constants and exceptional threshold are not evaluated.
The proof handles near rational ratios of the two starts as well as the
two-dimensional equidistribution case. The root checked the exact primary
analytic estimates against the original source PDF and reviewed the entire
argument. [Independent review](sources/root/PRIME_SUPPORT_REVIEW.md).

The fixed-band companion shows that, at greater heights, two disjoint
blocks can agree in all LCM valuations for p<=Ck for any fixed C. It proves
a quantitative existence bound and supplies four explicit examples whose
full LCMs differ. This identifies a limitation of fixed prime bands; it is
not a counterexample to the original conjecture.

## Large-height structure and exact subfamily exclusions

If a putative one-way divisibility has log m>100k^12, its degree d of
(b/a)^(1/k) is at least k/log_2(k), and it must share at least kd distinct
prime bases between the blocks, each with a uniquely assigned cross edge
and a shared prime power exceeding k. For prime k there are k^2 such
edges, and each gcd has an explicit lower and upper bound. The exact
product equation drives this restriction. It does not contradict the
existence of the complete shared-prime grid.

Under equal LCMs, a prime difference m-n and reduced product numerator
b<=65 are impossible at every height and length. A prime sum m+n+k+1
and b<=12000k are likewise impossible. A stated composite-difference
variant and an all-height finiteness result with bounded omega(b) and a
concentrated prime-power separation are also proved. The finiteness
result has no enumerated exceptional list.
[Proof review and prerequisites](sources/root/LARGE_HEIGHT_REVIEW.md).

## Coefficient-two and coefficient-six constructions

The coefficient-two team found and recovered exact points on the original
Selmer conics for masks10649644 and2277420. Both now give nonsingular
binary quartics with exactly common invariants. Independent root replay
reconstructed the original matching masks and checked the full polynomial
maps to the original elliptic curve. These points are auxiliary conic
points, not solutions of the quartics or the original LCM problem.

For coefficient six, nine presentations generate an eight-dimensional
cohomology subspace. Its exact intersections with Sel2(E0)=Sel2(E3) and
Sel2(E40)=Sel2(E43) have dimensions three and four respectively. The new
class c is independent of the previous four classes. The root replayed
all native local conditions and the separate intersection calculation,
including the rigorous lower/upper treatment of one partial local span.
These constructed dimensions do not bound the full Selmer groups above.

An exact norm witness also constructs a binary quartic for c. The root
checked the original conic, all scaling identities and an additional
full elliptic-map identity. Its verification is unconditional field
arithmetic, independent of the provisional class-group calculation used
to find the witness. Cassels--Tate pairings and the remaining quartics
are active work, not conclusions of these certificates.
[Detailed review](sources/root/SELMER_AND_COVER_REVIEW.md).

## Root numbers and actual calculation receipts

The coefficient-six local root-number computation gives signs +1,+1,-1,-1
for E0,E3,E40,E43. Root replay includes a separate prime-certification
audit and checks the difficult dyadic precision and isogeny-volume step.
No algebraic rank parity is inferred from these signs.

Eight independently executed replay receipts record zero exit statuses,
empty standard errors, frozen input hashes and exact output comparisons.
They cover the prime-support endpoints, fixed-band examples, large-height
auxiliary polynomials, two matching quartics, the larger coefficient-six
Selmer space, its new quartic, and the root numbers. The unbounded
mathematical statements rest on the reviewed proofs, not on finite tests.

Brave/Magma transcripts distinguish returned mathematics from timeouts,
internal errors and a cancelled calculation superseded by a local exact
witness. The exact quartic-pairing input is retained separately from the
completed certificate claims. A timeout or unfinished calculation is not
an upper rank bound, local obstruction, or acceptance.

## Remaining original obligations

The completed length-five coefficient cases4/3 and3 and root exclusions
coefficient2/class4 and coefficient6/class40 remain valid. Five full
length-five coefficient ratios and the arbitrary-length original remain
unresolved. The new height range leaves fixed lengths and larger heights
open. The large-height theorem leaves the required shared-prime grids
open. No reduction from all lengths to length five is asserted.

The lane is research/math-fleet/w12-justin-20261204, claim issue59, with
operations key justin-sun:jsp-000550 and run w12-justin-20261204. The work
continues under that claim; no second original is claimed.
