# G26: exact-pronic bulk pair with arbitrary fixed nonnegative trace

This is a separate extension of pronic_shifted_fifth.md. Mathematical graph-to-asymptotic proof; the companion auxiliary Lean checker is recorded separately. It assumes the bulk roots h,-h-1 occur, but does NOT assume the sum of all four distinguished roots is zero.

## Theorem and surviving profile

Let d=h(h+1) tend to infinity, N=d²+d/2+eta for eta in {0,1}, and G be an actual simple C4-free graph of minimum degree at least d. Suppose the nonprincipal spectrum contains four distinct integral roots h,-h-1,z,w, where z+w=t is a fixed nonnegative integer. Write r for all other nonprincipal eigenvalues counted with multiplicity. Then:

* If t=0 or t=1, liminf r/sqrt(d) >= (t+1)/(6 sqrt(5/2)). In particular the trace-zero smaller pair z=-w is now excluded with a square-root residual bound, despite the total unweighted four-root sum being -1 rather than zero.
* For any fixed t>=2, if r=o(sqrt(d)), then every subsequential surviving profile has (d+zw)/d->0, mean degree surplus alpha->0, normalized triangle-edge density rho->1/(2(t-1)). After a further subsequence, z=h+a and w=-h+b (interchange them if necessary), where a,b are fixed integers with a+b=t, a>=b+1>=1. Moreover 2(t-1)(a-b-1)^2 <= t^3. Their multiplicity fractions p,q satisfy
      a p=(b+1)q=1/(8(t-1)).
  Thus both smaller roots are macroscopic. This is a necessary profile, not an exclusion.
* More generally for any fixed t>=0, on a bounded-r/sqrt(d) subsequence for which (d+zw)/d tends to a nonzero limit, the same square-root lower bound (t+1)/(6 sqrt(5/2)) holds.

This does not settle t<0, unbounded t, bulk roots different from h,-h-1, or unrestricted Ramsey witnesses.

## 1. Actual graph residual and rank

Put c=zw, L=d+c, M=dI-A²-A, F=J+M, u_v=deg(v)-d, H_v=(Au)_v, and q_v=number of incident triangle edges. The capacity argument gives u_v binary eventually. As in the preceding note, F has signed entries with diagonal 1-u_v, and its absolute row sums are O(d). Write T=tr(A³)=sum q_v and rho=T/(Nd). Then

    (F²)_vv=N-d²-d*u_v-H_v+2*q_v-u_v,
    (AF)_vv=(FA)_vv=-q_v,
    tr(AF)=-T,
    tr(A²F)=d*N*(1-alpha)-T.

For the last identity, the off-diagonal entries of A² are binary and their product with F is nonzero only on triangle edges, where it is -1. On the diagonal deg(v)*(1-u_v)=d*(1-u_v).

Since the bulk roots satisfy M(x)=0 and the other pair satisfies x²-t*x+c=0, its M(x)=L-(t+1)x. The symmetric matrix

    R=F²-LF+(t+1)(AF+FA)/2

differs from M²-LM+(t+1)AM by

    J²+JM+MJ-LJ+(t+1)(AJ+JA)/2,

whose column space lies in span(1,M1,A1), dimension at most three. The polynomial part has rank at most r+1, hence rank R<=r+4. No commutation of A with J is used.

We have ||F||op=O(d) and ||F||F=O(d^(3/2)) by the absolute row bound and bounded entries. Also |L|=O(d), ||A||op<=d+1, t fixed. Thus ||R||F=O(d^(5/2)). On any subsequence with r=o(d), the nuclear norm of R is at most sqrt(rank R)||R||F=o(d³). Consequently its normalized diagonal absolute sum tends to zero, and |tr(AR)|=o(d⁴).

From the centered neighbor estimate H_v/d=alpha+o(1) in mean absolute value, and N-d²=d/2+O(1), we obtain, taking any subsequence with alpha->a0 and L/d->gamma,

    mean_v |1/2-alpha-u_v+(1-t)q_v/d-(L/d)(1-u_v)| -> 0.    (1)

Here every limiting alpha is in [0,1/2]: the high-degree vertices have H_v<=N-d² by the closed-leave row identity, and averaging the centered neighbor estimate over a positive fraction of high vertices yields a0<=1/2.

## 2. Trace transport

The exact trace against adjacency is

    tr(AR)=tr(AF²)+L*T+(t+1)*(d*N*(1-alpha)-T).

Each F column has O(d) support and entries bounded by one. The C4-free induced-edge bound gives |tr(AF²)|=O(N*d^(3/2))=O(d^(7/2)); the last term is O(d³) since t fixed. Dividing by d⁴ and using the nuclear bound proves

    gamma*rho -> 0                                         (2)

in the sense that if gamma is a nonzero subsequential limit, rho->0 along it.

If gamma is nonzero, the q_v/d term in (1) tends to zero in mean. On high vertices the limiting affine expression is -1/2-a0, so the high fraction tends to zero. Thus alpha->0, and (1) on the low class gives gamma=1/2.

## 3. The vanishing-gamma case when t=0

Suppose L/d->0 and t=0. On low vertices (1) is asymptotically 1/2-alpha+q_v/d, with q_v>=0 and a0<=1/2. The low fraction is bounded below, so vanishing mean absolute cost forces alpha->1/2 and

    sum_low q_v = o(Nd).

On high vertices (1) becomes -1+q_v/d+o(1) in mean. Hence

    sum_high (deg(v)-q_v)=o(Nd).

But let C count original edges between the high and low classes. Using the centered neighbor estimate,

    C=sum_high (d+1-H_v)=(1/4+o(1))*Nd.

The exact graph-level capacity inequality is

    C <= sum_low q_v + sum_high (deg(v)-q_v).

Indeed every high-low edge is either a triangle edge counted at its low endpoint or a nontriangle edge counted at its high endpoint. This is a contradiction. It rules out gamma=0 for the trace-zero pair, a case that a purely diagonal scalar test does not exclude.

For t=1 and gamma=0, (1) has no q term. The high fraction must tend to zero, but the remaining low expression tends to 1/2, a contradiction. Thus for t=0 or 1 every bounded-r/sqrt(d) subsequence necessarily has gamma=1/2, alpha->0.

## 4. The shifted fifth-moment contradiction for nonzero gamma

Use the finite inequality tr(A(F²-LF)) >= (L-1)T >=0 from pronic_shifted_fifth.md, since L/d->1/2. The principal centering there depends only on alpha->0 and L/d->1/2, so the same o(d³) error applies. The bulk eigenvalues contribute zero. On z,w,

    x*M(x)*(M(x)-L)=-(t+1)x²*M(x).

As t fixed, c/d->-1/2, so x²/d->1/2 and M(x)/d->1/2. From tr F=N(1-alpha), exactly as in the previous note, the combined multiplicity is (2+o(1))d when r=O(sqrt(d)). Their combined contribution is therefore

    -(t+1)/2*d³+o(d³).

Each exceptional term has absolute value at most (3 sqrt(5/2)+o(1))*d^(5/2). Hence nonnegativity requires

    liminf r/sqrt(d) >= (t+1)/(6 sqrt(5/2)).

This proves the first claim after the vanishing-gamma contradictions, and the nonzero-gamma part for every fixed t>=0. The constant for t=0 is sqrt(10)/30; t=1 gives sqrt(10)/15.

## 5. Necessary remaining profile for t>=2

Suppose r=o(sqrt(d)). The nonzero-gamma branch is impossible. Thus L/d->0. On high vertices the expression in (1) is -1/2-alpha-(t-1)q_v/d+o(1), forcing alpha->0. On the low class it is 1/2-(t-1)q_v/d+o(1). Therefore rho->1/(2(t-1))>0.

We show this positive triangle fraction forces both other roots to be macroscopic. For nonprincipal x, sum M(x)^2=O(d³) by the earlier exact residual-energy identity (or the Frobenius estimate for F and the O(1/d²) projection mass of 1 on the nonprincipal subspace). The exact polynomial identity

    x³-(d+1)x+d = -(x-1)M(x)

gives, using tr A=0,

    T=lambda³-(d+1)lambda-d(N-1)
      -sum_nonprincipal (x-1)M(x).

The principal term is o(d³), since lambda=d+o(1), and the exceptional sector contributes O(r*d^(3/2))=o(d³). The bulk contributes zero. If the combined z,w multiplicity k were o(N), Cauchy-Schwarz would bound its sum by O(d² sqrt(k))=o(d³), contradicting rho>0. Thus at least one of z,w is macroscopic on every such subsequence. Its squared M contribution implies M(x)=O(sqrt(d)), hence |x|=h+O(1); fixed t forces the other root to have opposite sign and also |x|=h+O(1).

Pass to a subsequence of fixed integral shifts z=h+a,w=-h+b, a+b=t. Let p,q be limiting fractions of their multiplicities. Then

    M(z)/h -> -2a,
    M(w)/h -> 2(b+1).

Dividing tr F=N(1-alpha) by Nh gives a p=(b+1)q. The preceding cubic trace identity divided by Nd gives rho=2a p+2(b+1)q. Thus both products equal rho/4=1/(8(t-1)), so a,b+1>=1 and p,q>0. Finally the unshifted signed inequality tr(AF²)>=-T gives a further ordering. Principal centering (with L=0 in the expansion of the preceding note) has error O(d³), negligible after division by d^(7/2). The exceptional contribution is O(r*d^(5/2))=o(d³). Hence the limiting signed fifth moment is

    4*a²*p-4*(b+1)²*q = rho*(a-b-1) >= 0.

Since rho>0, a>=b+1. A sharper upper bound follows from the actual concentration of triangle degrees, not just their global mean. Let p_v be the off-diagonal positive support size of F. The finite formula p_v=N-1-d²-d*u_v-H_v+q_v, together with alpha->0 and (1), gives p_v/d -> 1/2+rho in mean absolute value. All these normalized support sizes are uniformly bounded. The local signed decomposition gives tr(AF²)=sum_v [b(P_v)+(2u_v-1)q_v], where b(P_v) is the ordered induced edge count on the positive off-diagonal support. C4-freeness yields b(P_v)<=p_v^(3/2)+p_v/2 by the induced-codegree bound. The diagonal and triangle terms are O(d³). Thus

    limsup tr(AF²)/d^(7/2) <= (1/2+rho)^(3/2).

Combining with the spectral limit gives rho*(a-b-1)<=(1/2+rho)^(3/2). Substituting rho=1/[2(t-1)] and squaring nonnegative quantities yields

    2*(t-1)*(a-b-1)^2 <= t^3.

For example the maximally imbalanced shifts (a,b+1)=(t,1) are excluded for all t>=5, since 2*(t-1)^3>t^3 there (the ratio (t-1)/t increases with t). For t=2 this forces a=2,b=0 and rho=1/2, p=1/16, q=1/8. This is a necessary profile, not a realization or a contradiction. This proves the asserted necessary profile.

No complete exclusion for t>=2 is claimed. The proof only treats the specified exact-pronic bulk pair and fixed nonnegative trace; it is not a result for every four-singleton spectrum. The root remains open.
