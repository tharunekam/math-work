# Explicit finite zero-template bound

Addendum to srg_template_dispersion.md, not a canonical Ramsey proof. The compactness argument there gives liminf E/(Nm)>=1/2 when mu=0. Here we make it quantitative, with a conservative explicit threshold.

Use the same notation: m=2 mod 6, N=m^2+m/2+1, d=m-j, a=4j+3, original graph simple C4-free of actual minimum degree d, maximum degree D, leave degrees ell, k=N-1-d(d-1). For mu=0 and any nonnegative integral lambda let E be the ordered common-neighbor L1 residual. For every real 0<eps<=1/100, if d>=8a^5 and m>=300a^4/eps^3, then

    E >= (1/2-5eps) N m.

In particular m>=300000000 a^4 and d>=8a^5 suffice for E>=0.45 N m. Combining with the positive-mu explicit estimate in the preceding proof now gives an entirely finite uniform bound for all integral templates:
    E >= Nd/[4a(1+768a^4)]
under d>=max(8a^5,300000000 a^4).
This holds simultaneously for every j<=J on the same progression by taking the corresponding threshold at a=4J+3 and d=m-J. The constants are deliberately loose; no claim of optimality.

## Proof

We may assume E<Nm; otherwise the conclusion is immediate. Put z_i=ell_i/m, tau=(lambda+1)/m. The exact weighted wedge-cost and spectral bounds proved in srg_template_dispersion.md give
    sum_i z_i|z_i-tau| <= E/m^2 < N/m,
    (1/N)sum_i z_i(z_i-D/m) <= (k^3+E)/(Nm^2) <= (a^3+1)/m <= eps.
Here k<=ad<=am, N>=m^2, D<=m+2a, and D/m<=1+eps<=2.

Write g_i=m+r_i and bar r=mean r. The r_i are integers with |r_i|<=2a, their range is at most 2a, and x=g-mean(g)1 has squared norm at most 4a^2 N. The centered adjacency bound from the square identity gives
    ||Ax||^2 <= (D-1+k)||x||^2 <= 8a^3 mN.
The leave-degree formula reads
    z_i=l(r_i) - ((bar r-1)r_i)/m - (Ax)_i/m,
    l(r)=3/2-bar r-r.
The deterministic error has magnitude <=5a^2/m<=eps/2. Thus at most 32a^3 N/(eps^2 m) vertices fail |z_i-l(r_i)|<=eps. Also at most N/(eps^2 m) vertices have both z_i>eps and |z_i-tau|>eps, by the weighted cost.

Call a vertex good if it fails neither test; let b be the bad fraction. Then
    b <= 33a^3/(eps^2 m) <= eps/(8a) <= 1/100.
Partition the good vertices into G0 (z_i<=eps) and G1 (z_i>eps, hence |z_i-tau|<=eps). The offsets in G0 satisfy l(r_i) in [-eps,2eps]; the offsets in G1 satisfy l(r_i) in [tau-2eps,tau+2eps]. Each interval has length <1, so each set uses at most one integral degree offset.

### There must be two distinct good degree classes

If all good vertices have the same offset r, then |bar r-r|<=4ab<=eps/2. Hence |z_i-(3/2-2r)|<=3eps/2 for all good vertices. If r>=1 this is incompatible with z_i>=0. If r<=0, all good vertices have z_i>=7/5 and z_i-D/m>=3/10, so each contributes at least 21/50 to the moment average. A bad vertex contributes at least -(D/m)^2/4>=-1. The resulting mean is at least (1-b)21/50-b>eps, contradiction. Therefore both G0 and G1 are nonempty and have different offsets.

Let s be the offset of G0 and r that of G1. Because tau>=0, l(r)-l(s)>=-4eps>-1, so h=s-r is a positive integer. Let f=|G1|/N and p=|G0|/N, with f+p=1-b. There is an error eta, |eta|<=4ab<=eps/2, such that
    bar r=s-hf+eta.
Since l(s)=3/2-2s+hf-eta lies in [-eps,2eps],
    |hf-(2s-3/2)| <= 5eps/2.
In particular s>=1 (otherwise the right integer-offset expression is negative and too far from hf>=0), and hf>=1/2-5eps/2>=2/5.

For each vertex in G1, z_i>=h-2eps. If h>=2, then z_i>=9h/10 and z_i-D/m>=9/10. The positive contribution to the moment average is at least (81/100)hf>= (81/100)(2/5). Vertices in G0 contribute at least -2eps each and bad vertices at least -1 each. Hence the mean is at least (81/100)(2/5)-2eps-b>eps, again a contradiction.

It follows that h=1. Since f<=1 and |f-(2s-3/2)|<=5eps/2 with integer s>=1, s=1 and r=0. Consequently
    1/2-5eps/2 <= f <= 1/2+5eps/2,
    p >= 1/2-3eps.
Every G1 vertex has z_i>=1-2eps and |z_i-tau|<=eps, so tau>=1-3eps.

### Odd original degree creates a cost on each almost-isolated row

Every G0 vertex has original degree m+1, which is odd, hence ell_i>=1 by the matching structure of the original neighborhood in a C4-free graph. For those vertices z_i<=eps and tau>=1-3eps, so
    ell_i |ell_i-1-lambda| = m ell_i |z_i-tau| >= m(1-4eps).
Their total gives
    E >= N p m(1-4eps)
      >= Nm(1/2-3eps)(1-4eps)
      >= Nm(1/2-5eps).
This is the claimed explicit bound. The proof relies on exact actual-graph identities, not on a prescribed leave realization.

## Verification boundary

The preceding two checked scalar modules and finite matrix work are separate from this explicit good-vertex concentration argument; the latter is a mathematical proof, not end-to-end Lean. The constants can be checked with rational arithmetic. The previously open N=4000 candidate is not addressed by this large-degree theorem, and no general upper bound on E for arbitrary leave graphs is known.
