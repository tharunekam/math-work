# Local parity circuits with four independent cuts

A new phase-independent obstruction to the four full-period mixed Bose charts.
Scope: two translated copies of D and two of E=5D, with independent chart
phases, arbitrary thinning, and disjoint physical pieces of at most V=q²−1
sites. This is **not** an unconditional asymptotic obstruction yet, and not
a proof of Erdős 30. It strengthens the earlier global parity argument by
forcing missing *short within-piece* distances rather than merely requiring
complementary pairs.

## Finite theorem

Let q=2^e, e odd, and use the Bose relative difference sets D,E of size q in
Z/V. Fix 0<L<V/3 and let J={1,...,L} minus the multiples of q+1. For each
r in J there are unique ordered pairs (d_i,d_j),(e_k,e_l) with difference r
modulo V. Call this a row. A circuit is an odd set of rows in which each
typed D or E label appears an even number of times. Let C be a family of
T pairwise row-disjoint circuits, and Delta the largest number of circuits
incident to any single typed label. For a base pool X and phase b, a circuit
is spoiled if any of its X-pairs wraps under b (the ordinary representative
difference is r−V). Let M_X be the maximum number spoiled at any one phase.

Consider an integer Sidon packing with two pieces in independent translates
of each pool. Normalize all chart labels and choose just one physical
representative per represented typed label. If h typed labels are missing,
then the number S of distinct positive within-piece gaps in [1,L] of this
reduced packing satisfies the exact bound

    S <= |J| - max(0, T - 2 M_D - 2 M_E - Delta h).

Proof. At most Delta h circuits touch a missing label, and at most
2 M_D+2 M_E wrap in any of the four phases. In a surviving circuit color
each D label by which of the two D pieces contains its representative, and
similarly for E. Write p(r) in F_2 for the sum of the four endpoint colors.
The even incidences give sum p(r)=0 on each circuit. Its odd size forces
p(r)=0 for at least one row. This means both pairs are monochromatic or
both are bichromatic. Both monochromatic would realize the ordinary
positive gap r in two distinct pieces, since neither pair wraps. This
contradicts the integer Sidon difference property. Both bichromatic
therefore hold. By uniqueness of the base residue pairs, r cannot occur
as a within-piece gap in any of the four pieces. Row-disjointness gives
distinct absent gaps for the surviving circuits. Every within-piece gap
in [1,L] belongs to J by the relative difference property. This proves
the inequality. This is valid for arbitrary relative phases and cuts,
including ones chosen after the label coloring.

The abstract triangle parity implication and the disjoint-family counting
step have been written in ShortParityCuts.lean for independent Lean checking.
The physical argument and finite certificates below are ordinary mathematics
and executable finite evidence, not a Lean proof of the entire inequality.

## Two genuinely different sources of triangles

Rows whose three D endpoints form a triangle and whose three E endpoints
also form a triangle are odd circuits. There are two alignment families:
D−E fibers (same orientation) and D+E fibers (opposite orientation).
For r represented by (d_i,d_j),(e_k,e_l), its keys in those families are
t_-=d_i−e_k=d_j−e_l and t_+=d_i+e_l=d_j+e_k modulo V. Inside either
fiber, three matching edges of a triangle give a circuit. A triangle
cannot occur in both alignment families: its three E labels would be
invariant under a reflection plus translation. Since V is odd, such a
three-element set has a fixed midpoint and the other two labels form a
three-term arithmetic progression with it, forbidden by cyclic Sidonicity.
This is why including reflected fibers gives additional certificates.

A triangle with all three circular gaps <= L in an odd cyclic group, with
3L<V, lies in a unique short covering arc of length <= L (one of the
three consecutive circular gaps must exceed L, and the complementary arc
then has length <= L). Exactly the cut phases that put the cut inside
that arc spoil a triangle. Thus an interval sweep gives the exact maximum
spoiled by one cut, without enumerating four phase tuples. It is independent
of the greedy packing procedure and can be replayed directly from the
triangles. Every accepted triangle has been separately checked for even
typed incidence, and every chosen row occurs once.

## Checked finite certificates, new (no earlier sweep repeated)

At q=512, L=4095, the two families have 30 and 29 triangles, respectively;
58 row-disjoint triangles were packed. Every D cut spoils at most 4,
every E cut at most 5, and each omitted typed label spoils at most 2.
Hence S <= 4088 - max(0,40-2h).

At q=2048, L=65535, the two families have 484 and 517 triangles;
967 row-disjoint triangles were packed. Every D cut spoils at most 29,
every E cut at most 27, and each omitted label spoils at most 7.
Hence S <= 65504 - max(0,855-7h).

The script verify.mjs builds D and E directly from the primitive field
polynomials 0x40027 and 0x400003, checks the short relative-difference
table, finds triangles, packs by minimum summed row-degree, then independently
checks the certificate via label parity and an arc sweep. The raw JSON
certificates are included. A separate Python 3.13.5 implementation used
the union of individual wrap intervals (rather than the short-arc sweep)
and obtained the identical counts, earliest maximizing cuts, certificate
lengths and SHA-256 digests recorded in evidence.json. These are universal
finite inequalities for the specified four-chart model, not optimal ruler
bounds; no finite equidistribution claim is made.

## An asymptotic criterion that would exclude the full four-phase model

For any hypothetical sequence of Sidon packings with 2q−o(q) marks in four
consecutive full-period pieces, the earlier W65 moving-window Cauchy-Schwarz
argument forces each fixed-length fractional bin of each piece to contain
the uniform share of marks. This remains true if the last O(q) sites of
each natural (q+2)^2-site window are discarded: each such strip supports
O(sqrt(q)) marks, and the total length is (4+o(1))V. The at-most-four
duplicate typed labels can be discarded, so h=o(q).

Take a fixed delta in (0,1/3) and L=floor(delta V). Uniformity gives
S=(delta−delta²/2+o(1))V, by counting unordered pairs at distance at most
delta V in each piece. Therefore the exact finite theorem contradicts
near-full packing if one can construct row-disjoint circuits with

    liminf (T−2 M_D−2 M_E)/V > delta²/2.

Indeed |J|=(delta+o(1))V, and Delta<=q−1 because each label appears in
at most q−1 unoriented rows, so Delta h=o(V). The verified q=512,2048
certificates with delta=1/64 have respectively 40 and 855 clean circuits
against uniform missing scales 31.98 and 511.98. This is encouraging
finite evidence for the strict-margin criterion, **not** a proof of it
along an unbounded sequence.

Next analytic target: prove quantitative short-arc joint equidistribution
of matching triangles in both D−E and D+E fibers, uniformly at every cut,
and control shared-row triangles in their union. A lower bound with a fixed
strict margin and the above cut maxima would establish a genuine
phase-independent asymptotic exclusion of this construction family, but
would still not settle the general lower-bound or upper-bound arms of
Erdős 30. No existing public problem ownership or publisher state was
changed. This disjoint collaboration packet is based on the released
W65 generation-3 head b24d7742eb56a0ff4e71db120115d39a6a74ee3f and the
prior global parity-energy branch a43c1a1da678e885897268a49b90e15415341509.
