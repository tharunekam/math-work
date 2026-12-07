# Many forbidden small displacements, down to a donor's pair-spacing scale

Let E be an n-site subset of an ordinary integer B₃ row A, n≥3, in an interval of diameter at most Dn³, D≥1. Write ΔA for its ambient positive site differences. Fix integers h,s≥1 with 36Dn≤h and hs≤Dn³. On the progression s,2s,…,(h−1)s, at least one of the following holds:

* At least h/(576D) positions are in ΔA.
* At least h/(384D) positions each have at least n/(1920D) pairwise vertex-disjoint four-site representations u+v−w−z with u,v,w,z all different in E. Every such position is forbidden from ΔA, even if the ambient endpoints share sites with the donor.

In particular, if the first count is at most h/(576D), the second conclusion always holds. The local scale restriction h of order n is best possible in general for s=1: arbitrarily large genuine B₃ donors with D bounded by an absolute constant can have no positive four-site defect, or native gap, up to 2n. This finite dichotomy concerns four-site differences that forbid genuine native gaps. A six-site difference does not have that property.

## Counting proper strict pair discrepancies

Translate E into [0,Dn³]. Its unordered strict pair sums are distinct, and form a set S of size n(n−1)/2≥n²/3. Group S by residue modulo s and by consecutive intervals of length hs. There are at most 2Dn³/h+s≤4Dn³/h groups. For each group count its unordered pairs. By Cauchy–Schwarz the total is at least

    |S|²/(2 · number of groups) − |S|/2
      ≥ nh/(72D) − n²/4 ≥ nh/(144D).

Each counted pair gives a positive difference ks with 1≤k<h. Let r(d) count all ordered strict-pair records (larger sum first) at difference d>0. If the bottom and top pair share a site, the remaining two sites give the unique directed native gap at d. Conversely, if d is an ambient native gap there can be no strict disjoint four-site record: adding its two ambient endpoints would give a forbidden equality of three-sums. So on a native d there are at most n records, all with a shared site.

On a nonnative d all records have four distinct sites. Two different records cannot share a site in the same role (top vs bottom). For example cancelling a common top site leaves an equality of three parent sites on each side; noncancellation in the original strict pairs forces both the other top site and the whole bottom pair to agree. Thus r(d)≤n/2 on nonnative d and a site lies in at most two records, one per role. Choosing any record and discarding all incident ones removes at most five records. A matching of at least r(d)/5 remains.

The total contribution of at most h/(576D) native displacements is at most nh/(576D). The nonnative total is at least nh/(192D). Discard differences with r(d)<n/(384D); this loses at most nh/(384D). Each remaining r(d)≤n, so there are at least h/(384D) such displacements. The matching bound gives the asserted multiplicities. Deleting fewer than n/(1920D) arbitrarily chosen donor sites leaves at least one true witness at each of these displacements simultaneously.

## Simultaneous witnesses in many critical blocks

Suppose a *common* parent A has at least c L^(1/3) sites in some interval of diameter L at every sufficiently large L. The same assertions apply within a finite tested range when the necessary smaller and larger radii are present. The signed native-gap packing bound of FiniteHorizonBlockTagTests.md gives |ΔA∩[1,L]|≤C_c L^(2/3); integer floors or restriction to geometric sampling change only constants. Thus for h≥C'_(c,D)s² the native alternative contributes at most h/(576D). Any donor satisfying 36Dn≤h≤Dn³/s has the second conclusion.

Take disjoint critical blocks E_j with |E_j| comparable to R^(j/3), diam(E_j)≤R^j, in this same parent, with uniform constants. Such blocks follow by the geometric disjoint selection from MovingWindowDigitCompression.md. Increase D once so D|E_j|³≥R^j for all considered j. Fix large h and 1≤s≤c' sqrt(h) with c' sufficiently small. There are at least a constant times log h indices j with

    log_R(hs) ≤ j ≤ 3 log_R h − C'',

so every one of these blocks supplies at least γh popular forbidden multiples, γ=1/(384D). Count incidences between these blocks and k∈[1,h−1]. At least γh/2 different k are popular in at least γ/2 times the number of these blocks. In particular a positive proportion of the tested positions have disjoint four-site matchings of size ≥|E_j|/(1920D) in each of Ω(log h) different, pairwise disjoint populations. The same d=ks works in those populations and is absent from the entire ambient ΔA. The populations selected can depend on d. For a truncated parent the tested horizon must reach the largest used block and the radius hs. The common forbidden positions and their surviving records do not entail that an actual positive native gap must enter their union, which is the remaining obstruction.

## A sharp example for the local scale

For primes p>3 let B=4p and take the p integers

    E_p = { B²t + B(t² mod p) + (t³ mod p) : 0≤t<p }.

They are an ordinary B₃ row. Sums of up to three digits introduce no carry, and the first three power sums modulo p recover any multiset of three parameters by Newton's identities. The diameter is at most 21p³. For distinct unordered pairs, including doubles, the high two-digit integers B(t+u)+(t² mod p)+(u² mod p) differ: the first two power sums recover the pair over the field. The bottom-digit pair sums have total range at most 2(p−1). Hence distinct ordinary pair sums are separated by at least B−2(p−1)>2p. All positive strict four-site defects and all native site gaps exceed 2p. This is a finite sharpness statement under bounded cubic diameter. An infinite all-scale origin or moving-window construction is not claimed.

The companion regression checks exact pair roles, strict records and disjoint witness selections on ordinary moment parents, including stepped intervals at the hypotheses of the finite dichotomy, and separately verifies the example's lower barrier for every unordered pair with repetition.

The finite benchmark uses eight prime-size ordinary donors, 38 qualifying progressions and six cases with no ambient native multiple at all. In those six cases the direct counts found between 5,172 and 10,616 distinct popular forbidden displacements per tested progression. At primes 41,47,53 the step is p and the bottom cubic digit permutes the residues, giving an independent reason all native multiples are absent. The small examples test the exact computation and both alternatives rather than sharp multiplicity constants.
