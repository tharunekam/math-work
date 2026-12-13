# G26: shifted signed fifth moment closes the exact-pronic zero-sum four-root branch

Status: mathematical graph-to-asymptotic proof, with auxiliary Lean source in regular/PronicShiftedFifth.lean. The theorem is not the unrestricted Erdős 552(ii) root.

## Statement

Let d=h(h+1) tend to infinity, N=d²+d/2+eta with eta in {0,1}, and G be an actual simple C4-free graph of minimum degree at least d. Suppose four distinct integral nonprincipal adjacency eigenvalues have unweighted sum zero. Let r count all other nonprincipal eigenvalues, with multiplicities. Then along every such sequence

    liminf r/sqrt(d) >= 1/(3 sqrt(5/2)) = sqrt(10)/15.

In particular the irregular six-distinct-eigenvalue pattern with irreducible quadratic principal factor and four integral nonprincipal singletons of unweighted sum zero is excluded for sufficiently large exact-pronic d: the other principal conjugate is the sole exceptional nonprincipal eigenvalue. The statement also holds for regular graphs. No claim of a linear bound in the previously unresolved submacroscopic branch, of an explicit finite threshold, or of unrestricted forbidden orders.

## 1. Reduction to the only surviving profile

Use zero_sum_four_integer_roots_rank.md, corrected at 94a19651abfe0c30016bba03f14d79f89567e766. If r/sqrt(d) is bounded, then r=o(d). On every subsequence with bounded ratio we may pass to a further subsequence on which that proof's necessary profile holds: the two macroscopic roots are exactly h and -h-1; the remaining roots z,w obey

    z+w=1, c=zw, c/d -> -1/2,
    alpha=mean(deg-d) -> 0.

For clarity, the previous reduction is based on the rank <=r+3 of the closed-leave quartic residual, its diagonal absolute sum and the trace against A. If the macroscopic roots are x=h+k,y=-h+l with bounded integral shifts, then (d+xy)(d+zw)=O(d). The half-integer diagonal argument forces l=k-1, and if gamma=(d+zw)/d has nonzero limit the trace against A forces k=0 (the limiting triangle fraction equals 1+x+y, and x+y is odd). The vanishing diagonal cost then forces alpha->0 and gamma->1/2 at the nearest bands. If gamma=0 the preceding half-integer diagonal cost is already contradictory. We do not discard the nonzero gamma term.

It is enough to prove the quantitative lower bound on a subsequence with bounded r/sqrt(d) and this profile. Put L=d+c, so L/d->1/2 and L>=1 eventually.

## 2. A finite graph-level signed trace inequality

The following finite inequality holds for any simple C4-free graph of minimum degree at least a nonnegative integer d, without a bound on the surpluses. Let A be adjacency, J the all-ones matrix and u_v=deg(v)-d>=0. Define

    M(X)=d-X²-X,
    F=J+M(A).

Off the diagonal F_iv is +1 at a nonneighbor with zero common neighbors, -1 at an original edge in a triangle, and zero otherwise. Its diagonal is 1-u_v. Write p_v,n_v for the indicator vectors of the positive and negative OFF-diagonal supports of the v-th column; b_v=(1-u_v)e_v. Let q_v=|supp n_v| count original triangle-edge neighbors.

Every original neighborhood induces a matching by C4-freeness; its matched vertices are precisely supp n_v. Thus n_v^T A n_v=q_v. There are no original edges between supp p_v and supp n_v: a positive off-diagonal vertex adjacent to a negative vertex would have a common neighbor with v. There are also no original edges from v to supp p_v. Consequently, using F e_v=p_v-n_v+b_v,

    (F e_v)^T A(F e_v)=p_v^T A p_v+(2u_v-1)q_v >= -q_v.

The previous signed-fifth support calculation for diagonal -u_v gives the same result by shifting by I; this local mechanism is not claimed as a new independent discovery. The new use is to subtract the parameter-dependent first signed moment. Since sum q_v=tr(A³)=T>=0, we get tr(AF²)>=-T. Moreover tr(AF)=-T, since tr(AJ)=tr(A²) and tr(A)=0. Thus for every real L>=1, without any spectral, degree-spread or regularity assumptions,

    tr(A(F²-LF)) >= (L-1)T >= 0.                 (1)

## 3. Principal centering to o(d³)

Write lambda for the largest adjacency eigenvalue, and x_i for the others, all repeated with multiplicity. At the nearest bands the capacity bound (d-1)deg(v)<=N-1 gives binary surpluses u_v in {0,1} for sufficiently large d. The symmetric closed leave Q=J+dI-A² has maximum absolute row sum <=N-d²+d=(3/2+o(1))d, by the binary surplus row identity. On vectors perpendicular to 1, A²=dI-Q in quadratic form. Min-max gives

    |x_i| <= (sqrt(5/2)+o(1))sqrt(d).

The largest eigenvalue is simple and positive for large d, because it is at least d and all other absolute eigenvalues satisfy this bound. Also lambda<=d+1. Let e=1/sqrt(N)*1 and w_i be the squared projection of e onto an orthonormal eigenbasis, indexed by 0 for the principal direction. Then

    sum w_i (x_i-d)² = ||(A-dI)e||² = alpha,

with x_0=lambda. Hence 1-w_0=O(alpha/d²)=o(d^-2). The Rayleigh quotient sum w_i x_i=d+alpha implies lambda-d=alpha+O(d(1-w_0))=o(1).

Set f0=N+M(lambda). Since N=d²+d/2+eta,

    f0=N-lambda²-lambda+d = d/2+o(d).

In particular f0-L=o(d). Expanding F=J+M(A) and using J=N ee^T gives the exact identity

    tr(A(F²-LF)) =
      sum_i x_i M(x_i)(M(x_i)-L)
      + N sum_i w_i x_i(2M(x_i)+N-L).

The i=0 contribution equals lambda*f0*(f0-L) plus

    (w_0-1)lambda*N*(2M(lambda)+N-L).

The first term is o(d³); the second is O((1-w_0)d*N²)=o(d³). The nonprincipal part of the second sum is O((1-w_0)*N*sqrt(d)*(N+d))=o(d^(5/2)). Therefore

    tr(A(F²-LF)) =
      sum_nonprincipal x_i M(x_i)(M(x_i)-L) + o(d³).       (2)

This centering controls the irregularity at the required scale d³, not just at d^(7/2).

## 4. Size and sign of the smaller sector

The bulk roots h and -h-1 satisfy x²+x=d exactly, so M(x)=0. For either smaller root x=z,w, the trace-one quadratic x²-x+c=0 gives

    M(x)=L-2x,
    x*M(x)*(M(x)-L)=-2*x²*M(x).                 (3)

Also x²/d->1/2 and M(x)/d->1/2, uniformly for these two roots, without any equal-multiplicity hypothesis.

Let k be their combined multiplicity. The exact trace tr F=N(1-alpha), along with tr F=N+sum M(x_i), yields

    N(1-alpha)=f0+sum_small M(x_i)+sum_exceptional M(x_i).

Each exceptional M is O(d); since r=O(sqrt(d)), its total is o(d²). As f0=O(d) and N~d², we obtain k/d->2. It follows from (3) that

    sum_small x_i*M(x_i)*(M(x_i)-L)=-(1+o(1))d³.

This is the essential signed obstruction: both smaller roots contribute negatively after the shift, so their multiplicity imbalance cannot cancel the leading term.

## 5. Quantitative residual lower bound

For every exceptional nonprincipal x, uniformly,

    |x| <= (sqrt(5/2)+o(1))sqrt(d),
    |M(x)| <= (3/2+o(1))d,
    |M(x)-L| <= (2+o(1))d.

Thus each exceptional absolute contribution to (2) is bounded by (3 sqrt(5/2)+o(1))d^(5/2). Combining (1)-(3),

    0 <= -d³+(3 sqrt(5/2)+o(1))*r*d^(5/2)+o(d³).

Hence every bounded-ratio subsequence has liminf r/sqrt(d)>=1/(3 sqrt(5/2)). Unbounded ratios cannot violate the assertion. This completes the exact-pronic nearest-band zero-sum four-singleton branch with a square-root residual multiplicity bound. The previous all-fixed-offset noncentral rational result and two-square linear bound are unaffected.

## Scope and controls

The finite sign inequality applies to actual graphs, not arbitrary leave matrices. The coefficient is a lower bound, not asserted optimal. The argument uses neither equality of multiplicities for z,w nor triangle-density convergence after the preceding reduction. The small graph controls include K3 with tr(AF²)=-tr(A³)=-6 and the actual nearest-band d=3,N=10 graph Iu?gqWcCg with tr(AF²)=-8 and tr(A³)=24. Thus unshifted positivity would be false. The exact audit tests integer graph and rational scalar identities, not the existence of large Ramsey witnesses. The reduction is cited from the earlier corrected mathematical proof, and the full argument is not formalized end-to-end in Lean. No external novelty claim or prize submission.
