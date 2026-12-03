# Combining the residue profile with binary saturation

These are paper consequences of BOUNDED_RANK.md and the independently reviewed RECORD_WINDOWS.md in the uniform agent's directory. They do not prove that the period is a power of two, or that 1 is the only odd denomination when the period is greater than 2.

Write H_r=H_0+g(r) for the typical rank profile modulo the stabilized tail gcd p. Put H=max H_r, m=H−H_0, and Q=2^m. Under the first binary departure A above B=2^k, the global bound f≤k applies. Then

* p≥Q.
* For 0≤t<Q, the unique minimum representation of t modulo p by the exceptional coins is its actual binary expansion, and g(t mod p)=wt(t).
* Whenever two of the powers through B are congruent mod p, both must be divisible by p. For odd p>1 this excludes ord_p(2)≤k, because the powers 1 and 2^ord repeat in a nonzero residue.
* If all positive differences have multiplicity at most two, then H_0≥3. In particular any counterexample with p>1 has H≥4.

## Proof of the binary residue block

The statements are trivial for m=0 with Q=1; if p>1 then m≥1. Choose an arbitrarily large multiple n of p such that the rank at every translate in a fixed sufficiently large finite interval equals its periodic profile. Such n exist because a finite union of upper-Banach-zero sets has upper Banach density zero. We may fix the threshold for small coins to be T=B. All the requisite comparisons involve only shifts of absolute value at most B+kT+p+1, which suffices.

For each 0≤v≤B, any optimum at n+v contains at least H_0 coins greater than T. Indeed, delete its members ≤T, of total value w≤kT. What remains has at least f(n+v−w)=H_(v−w mod p)≥H_0 members.

In particular R(n), of length H_0, contains exclusively coins exceeding T. At typical n in the zero class R(n) also has no exceptional coins; choose n satisfying that previously proved property. There is a first index u after zero at which H_(u mod p)=H, with u≤p. The earliest actual rank-H point from n is n+u, since the periodic profile holds throughout the chosen interval. If u≥B/2, the record argument forces every one of the k binary powers below B into R(n+u), in addition to at least one large coin (alternatively use the ordinary record argument for arbitrary origin). This contradicts f≤k. Thus u<B/2. Writing j=1+floor(log₂u), the strict record forces the j low bits into R(n+u), and the large-coin estimate supplies H_0 more. Conversely R(n)+binary(u) has at most H_0+j coins. Equality forces wt(u)=j, u=2^j−1 and j=H−H_0=m. Deleting binary digits from R(n+u) proves R(n+t)=R(n)+binary(t) for every 0≤t<Q.

Choose n also typical for the asserted exceptional normal forms and their fixed translates. A small multiple s of p could not belong to R(n+t), since f(n+t)=f(n+t−s) at these typical points. Hence every bit in binary(t) is exceptional. Because R(n) contains no exceptional denomination, the exceptional component of R(n+t) is exactly binary(t), and the periodicity proposition identifies it with the unique minimum residue representation in the class t mod p. Two different t in [0,Q) cannot have the same class because their binary multisets differ. This gives p≥Q. The separate restriction on congruent powers is immediate from injectivity of all exceptional denominations mod p.

## Why the zero-class height is at least three

Suppose H_0≤2. Every sufficiently large multiple n of p then has f(n)≤2 by the definition of limsup. A representation of this size using an exceptional denomination can cover only finitely many multiples: it must use two exceptional coins, since a single exceptional coin together with at most one multiple has nonzero residue. Thus every sufficiently large positive integer is a sum of at most two members of A={s/p:s∈S,p divides s}. Its nonzero difference multiplicities are at most two, inherited from S. This is impossible by the following elementary counting argument.

For any infinite sequence A of positive integers whose nonzero differences have multiplicity ≤C, let A(x)=|A∩[1,x]|. Then A(x)≤C' sqrt(x) for all x≥1 by counting pairs. If A were an asymptotic basis of order at most two, counting all its zero-, one-, and two-term sums up to x gives A(x)≥c sqrt(x) for every sufficiently large x, for an absolute c>0. Choose a fixed integer R so large that C'/sqrt(R)≤c/2. For each sufficiently large x the geometric block (x/R,x] has at least c sqrt(x)/2 points of A. Divide this block into at most 2x/D subintervals of length at most D, where D≤x is a large integer. For x≤c²D²/64, the mean occupancy is at least two. Cauchy−Schwarz bounds the total number of pairs in single subintervals below by M²/(4J), for M points in J bins of mean occupancy at least two. This is at least c²D/32. Apply this to the disjoint blocks with x=R^j D in [D,c²D²/64]. Their number tends to infinity with D. The resulting total number of positive differences of size at most D eventually exceeds CD, whereas the multiplicity hypothesis bounds it by CD. Contradiction.

## Unresolved arithmetic constraint

The group-theoretic description alone allows non-power-of-two periods: Z/5 with generators 1 and 2 has unique shortest multisets for every residue. This example is only about the residue constraint, not a counterexample to the root. The absolute low coins and their congruences exclude numerous small periods. For p much larger than the initial binary prefix, their nonzero residues can all be distinct; an exceptional coin may lie above p as an ordinary integer. We do not have a proof that all exceptional representatives lie below p, that p=Q, or that the group congruence of two competing sums forces equality of their positive actual totals. Treating congruent sums as an actual tie would incorrectly discard these cases.
