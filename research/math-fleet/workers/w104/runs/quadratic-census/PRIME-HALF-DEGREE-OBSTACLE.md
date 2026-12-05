# Why the cubic theorem does not classify arbitrary powers in degree twice a prime

Write n=2p for an odd prime p≥5, Q=2^p, K=GF(Q), and L=GF(Q²). The only proper subfields of L are the binary field, GF(4), and K. An arbitrary invertible exponent is determined by its unit residues modulo the coprime factors Q−1 and Q+1.

## An infinite collection that cannot reduce in weight

Impose d≡−1 modulo Q−1 and let d be any unit r modulo Q+1. The Chinese remainder theorem gives a permutation on L for every r. Its restriction to K is inversion, which is APN in odd dimension, and the GF(4) restriction of a unit power has uniformity four. The restriction condition is unchanged up to Frobenius by every rotation and by compositional inversion. Every representative in those two full-degree orbits has binary weight at least p−1: its residue modulo Q−1 is a rotation of inverse and has weight p−1; cyclic Mersenne folding never increases binary weight. For p≥5 this rigorously prevents reduction to any binary cubic by these operations.

There are φ(Q+1)/2 distinct Frobenius orbits with this base inverse restriction up to rotation. Indeed, among representatives having base residue exactly −1, rotations that preserve that residue are the identity and 2^p, which changes r to −r. No unit r is equal to −r modulo Q+1. The only known standard orbit in this set is inversion itself. A Gold exponent restricted to K has weight two, unless it collapses to a Frobenius. A Kasami representative with nonzero index modulo p can be rotated so its index j lies in 1≤j≤(p−1)/2: negating the index amounts to a Frobenius rotation of the Kasami exponent. Then 1+2^(2j)−2^j has weight j+1≤(p+1)/2<p−1; a zero index gives the identity. Taking inverses cannot turn their base orbits into inversion because the base inverse orbit is stable under compositional inversion. No classification assumption is used in this separation of known families.

## A real-output test valid at every binary weight

More generally, write s=d modulo Q−1 and r=d modulo Q+1 for any invertible power. For x of nonzero relative trace T, let v=x/T and h=1/N(v)=T²/N(x). This gives v of trace one, with v^Q=v+1. The pairs {v,v+1} correspond exactly to H={h∈K*:tr(1/h)=1}, by the quadratic v²+v+1/h=0. Define g(h)=D(v)∈K. In terms of the Dickson polynomial D_r one has

    g(h)²=D_r(h)/h^s.

Indeed u=(v+1)/v has norm one, u+1/u=h, and D(v)=(1+u^d)/(1+u)^d. Its squared value is its relative norm, giving the displayed formula.

Apply this representation to x and x+1, which have the same relative trace T. If h'=T²/N(x+1), multiplicative scaling by T∈K gives

    Tr_(L/K)(D(x))=T^s (g(h)+g(h')).

In particular, if g is injective on H, every output lying in K comes from the base slice or T=1: equality h=h' means N(x)=N(x+1), hence T=1. There is also a converse for the existence of additional input slices above K. Given distinct h,h'∈H with g(h)=g(h'), choose w solving w²+w=1/h+1/h', possible since both reciprocals have trace one. The right side is nonzero, so T=1/w lies outside 0,1. Choose v from the quadratic at h and set x=Tv. Then N(x+1)=N(x)+T+1=T²/h', so this x really has a real derivative output away from both prescribed slices. Existence of such an input alone need not give six inputs at its output.

For example torus slope r=±2^j gives D_r(h)=h^(2^j). If gcd(2^j−s,Q−1)=1 then g is injective even on K*. When the base exponent s is APN, every full real output has at most four inputs: at most two from each slice, and the identity just proved rules out all other slices. For s=−1 this applies to every j because m=p is odd and gcd(2^j+1,Q−1)=1. As j ranges from 0 to p−1 these give p distinct Frobenius orbits with the fixed base inverse (the torus has 2 of order 2p), of which precisely one is ordinary inversion. The others all have weight at least p−1 even after compositional inversion, and all require non-real outputs for any six-input certificate.

## A nonstandard family that defeats even the joint two-slice test

Choose the specific exponent d=2−3Q modulo Q²−1, which has base residue −1 and torus residue 5. Here 5 is a unit modulo Q+1 since p is odd. Its rotation by Q is 2Q−3. It is in none of the known positive orbits since its torus residue differs from ±1 while its base residue is fixed at −1.

Every output b in K has at most four full-field inputs for this family. This is stronger than merely surviving a necessary test. To see it, write T=x+x^Q and N=x x^Q. For x and x+1 nonzero write N'=N+T+1. Then f(x)=x^5/N³ and

    f(x)+f(x)^Q = (T⁵+T³N+TN²)/N³.

This follows from x⁵+(x^Q)⁵=T⁵+T³N+TN². For T≠0 put z=T²/N. The last expression becomes (z³+z²+z)/T. The polynomial z³+z²+z=(z+1)³+1 permutes K because 3 is coprime to Q−1. Hence the relative trace of D(x)=f(x)+f(x+1) vanishes exactly when the analogous z values at x and x+1 agree, i.e. exactly when N=N' and T=1. Together with the base slice T=0, which includes the endpoints 0 and 1, these are all inputs giving outputs in K.

On T=0, inversion is APN. For b≠0, away from the endpoints the inverse equation is x²+x=1/b, with either zero or two solutions; the extra boundary pair is at b=1 where the quadratic has no solutions because p is odd. On T=1 use u=(x+1)/x, of norm one, and h=u+u⁻¹. The unordered pairs {x,x+1} correspond bijectively to h in the image, since h determines u up to inversion and u determines x. The output obeys

    D(x)²=h·(u⁵+u⁻⁵)=h⁶+h⁴+h²=((h+1)³+1)².

For example, x=1/(1+u) gives D(x)=(1+u^d)/(1+u)^d. As D(x)∈K, its square is its relative norm; the numerator norm is u^5+u^(-5), and the denominator norm is h^d=h^(-1) on the subfield. The cube map is bijective as before. Thus at most one unordered pair on each of the two input slices reaches a specified b. Any witness of six or more must have b outside K.

This explains two concrete rows that survived the full normalized base and trace-one scans. In both rows the archived exponent e has e⁻¹≡2(2−3Q) modulo Q²−1, so the rows represent the same general family.

| n | Archived exponent e | Output | Three input representatives |
|---|---|---|---|
| 34 | 10307882188 | 731808702 | 4715684004, 9019941752, 16417779628 |
| 38 | 54975424102 | 4161998546 | 22936568034, 61197629678, 189807823088 |

Each representative is paired with its XOR-with-one partner and the packed field model is specified in DEGREE34.md or DEGREE38.md. The numerical outputs are outside their respective subfields. The independent final-stage certificate replays check all six inputs and outputs. These rows prove rejection at these two dimensions; they do not classify this family for all odd primes.

The universal conjecture would require excluding arbitrary torus slopes and arbitrary admissible base restrictions simultaneously, through full-field derivative equations. A proof that every nonstandard candidate of uniformity four is equivalent to a cubic is not supplied by the subfield restriction, two-slice census or Frobenius/inverse symmetries. The family above demonstrates their precise limitation without supplying a counterexample to the conjectured count.
