# Positive integer cubic Bose lifts with nearly half as many unit-shift records as vertices

For every integer D≥2 and every sufficiently large power q of two, there exists a positive integer B₃ set A with |A|=q, diameter at most (4D+12)q³ and 1 absent from A−A, such that

    |(A+A) ∩ (1+A+A)| ≥ q/2 − 1 − q/(2D).

Moreover, the same q parameters admit an integer realization attaining **exactly q/2−1** unit-shift records with diameter O(q³ log(2+q)). The leading critical-scale coefficient can thus be made arbitrarily close to 1/2 with a fixed positive cubic density depending on the requested accuracy. The full circular exceptional shift has q/2 records; the one lost record has a doubled pair on both sides, and parity excludes it at ordinary shift one.

In contrast to rainbow triple records, these particular pair shifts always have a doubled upper parameter. The estimates concern ordinary unrestricted two-sums with repetitions.

## Choosing a primitive exceptional shift

Put K=F_(q³), F=F_q. Choose a primitive β∈K with Tr_(K/F)β=1, set θ=β+1 and use λ=β⁻¹ as generator of K×. Then Tr θ=0 in characteristic two, θ∉F, and λ=1/(θ+1) is the v=1 exceptional shift of [BoseChowlaShiftSpectrum.md](BoseChowlaShiftSpectrum.md). In these logarithms it is shift 1 modulo M=q³−1. The q elements of the logarithmic cloud form a cyclic B₃ set. The modular shift is absent from its difference set.

For completeness, such primitive elements exist for every sufficiently large q. The standard primitive-element indicator on K× is

    (φ(M)/M) Σ_(d|M) (μ(d)/φ(d)) Σ_(ord χ=d) χ(x).

This follows in a cyclic group by Möbius inversion. The trivial multiplicative character counts q² elements of trace one. For each nontrivial χ, additive orthogonality on F expresses its sum on the trace-one fiber using q−1 nontrivial Gauss sums on K, each of absolute value q^(3/2), with prefactor 1/q; the additive trivial term vanishes. The Gauss bound follows by expanding the squared absolute value, substituting x=uy, and summing the nontrivial additive character over y. Hence the trace-one primitive count is (φ(M)/M)(q²+O(2^ω(M) q^(3/2))). As 2^ω(M)=M^o(1), this is positive for large q. The latter divisor estimate follows directly by splitting prime factors below and above an arbitrary fixed power of 2.

## The modular rows form trees and cycles

Write e_x∈Z/M for the cloud coordinates. Each of the q/2 modular records has the form

    2e_c−e_y−e_z=1 (mod M).

The q/2 centers c are distinct, since doubling is injective in the odd-order group. Each lower vertex occurs in at most one lower pair. In the quadratic-pencil construction the lower roots are exactly the fibers of the degree-two map ψ, so distinct records have disjoint sets of lower parameters. Exactly one lower pair is repeated. Discard that row. No remaining row contains its own center, since this would make 1 a modular vertex difference.

Give every lower vertex a directed edge to its center. Each vertex has at most one outgoing edge and either zero or two incoming edges. Each finite component therefore has a sink or a unique directed cycle. At a cycle center, precisely one child belongs to the cycle; its other child begins a finite subtree. Some vertices may serve as roots of components or as isolated vertices.

## Uniform bound after cutting one depth class

The depth of a vertex is the number of outgoing steps until first reaching a sink or a cycle. For each row with positive-depth center, mark the residue of this depth modulo D. Delete all rows in a least frequent residue class, at most (q/2−1)/D rows. Delete both incoming edges with each such row. Every noncycle downward path from a root or from a cycle now has at most D+1 edges before a cut or a leaf; every D consecutive positive center depths include a deleted class.

Give every sink and every cycle vertex its canonical integer representative in [0,M). At a cycle center fix the off-cycle child's lift as 2z_c−1−z_y, where y is its already assigned cycle child. This is congruent to the required residue and lies between −M−1 and 2M. At any assigned noncycle center, lift one child within distance M/2 of its center, then set the other child by the exact equation. Both children differ from their center by at most M/2+1. No assignment conflicts because every child has at most one parent. All vertices receive representatives, and the bounded tree depths give total diameter ≤(4D+12)M. A common translation makes them positive. Their residues still imply the ordinary B₃ property. Every retained row is an exact integer unit shift with a distinct upper two-sum, yielding the claimed bound.

## Lifting all remaining rows

With no cuts, initialize sinks and cycles as above. In each rooted noncycle subtree give the heavier child (the one with more descendants, including itself) priority. Start each root with a fixed anchor h equal to its assigned lift, including an off-cycle root computed from a cycle equation. Keep the anchor on heavy edges. Given a center represented in [h,h+M), choose its heavy child's unique representative in that interval, then set the light child's representative by the exact row. Use this light child's lift as a new anchor for its whole heavy path. It lies between h−M−1 and h+2M, so the anchor changes by at most 2M+1.

The size of the current subtree drops by at least a factor of two every time a light edge is taken. There are at most log₂q such changes along a path. All representatives therefore occupy an interval of diameter O(M log(2+q)), and all q/2−1 retained rows hold exactly. Every ordinary record reduces to one of the q/2 modular records. The discarded double-to-double record cannot give an odd integer shift. Thus the ordinary count is exactly q/2−1.

[verify_bose_unit_integer_lifts.js](verify_bose_unit_integer_lifts.js) constructs ordinary positive-integer lifts for q=2,4,8,16,32,64, exhausts their triple sums, and checks all retained equations and all actual unit-shift overlaps. The full lifts give 0,1,3,7,15,31 records respectively. This is a construction of separate finite sets. It does not provide the nested critical integer sequence required to disprove Erdős 41.
