# Same-sign quadratic sectors: surviving branch and scale law (G26)

## Scope
At either nearest order N=d^2+floor(d/2)+eta, eta=0 or 1, consider simple C4-free graphs of minimum degree d tending to infinity. Suppose two disjoint pairs of roots of monic irreducible integral quadratics occur with equal multiplicities within each pair, together missing only r=o(sqrt(d)) nonprincipal eigenvalues. Suppose at least one pair is same-sign. Then, after passing to a subsequence, the only possible regime has a macroscopic mixed-sign pair of trace -1 and polynomial X^2+X-(d+B), and a submacroscopic positive same-sign pair p,q. Writing m,k for the corresponding multiplicities, alpha for mean degree surplus, T=p+q, D=(p-q)^2, and V=p^2+q^2-2d, the following necessary conditions hold:
 m/N -> 1/2, k/d^(3/2) -> 1/4,
 B integral, -O(d^(1/4))<=B<=O(1), D integral positive,
 alpha=O(d^(-1/4)), tr(A^3)=O(d^(11/4)),
 (4B^2+D)/sqrt(d) -> 1.
In particular, bounded B and bounded discriminant D cannot coexist. This applies to regular or irregular witnesses; in the latter six-eigenvalue problem with quadratic principal factor and two irreducible nonprincipal quadratics, the missed principal conjugate gives r=1. No universal nonexistence or exclusion of the last scale regime is claimed.

## Graph and spectral inputs
Use the prior submacro_quadratic_pairs.md (sections 1-2): for large d degrees belong to {d,d+1}, N=d^2+d/2+O(1), simple principal lambda=d+alpha+O(1/d), other roots O(sqrt(d)), residual E=sum_nonprincipal(z^2-d)^2=(3/2-2alpha)Nd+O(d^2). The trace is zero, second moment tr A^2=N(d+alpha), and 0<=tr A^3<=N(d+alpha). A pair of same-sign real nonzero roots of an irreducible monic integral quadratic has positive nonsquare integer discriminant congruent to 0 or 1 mod 4, hence at least 5.

## 1. Two macroscopic groups cannot contain a same-sign pair
If both groups have positive limiting multiplicity fractions, each root is within O(1) of a signed sqrt(d), by E. A same-sign pair's trace has magnitude (2+o(1))*sqrt(d), a mixed-sign pair's trace is O(1). Trace cancellation requires both pairs same-sign, with opposite signs, and m/N,k/N->1/4. The pair energy satisfies the elementary inequality
 (p^2-d)^2+(q^2-d)^2 >= (p-q)^2(p+q)^2/2.
Thus each contributes at least (2D+o(1))*d per pair, with D>=5; the combined energy divided by Nd has liminf >=5. This contradicts E/(Nd)<=3/2+o(1). The argument even works if only one of these same-sign pairs is irreducible and the other has distinct roots.

## 2. Submacroscopic group and forced trace
If one multiplicity is o(N), relabel k=o(N), m~N/2. The macroscopic pair must be mixed-sign: a same-sign trace of size ~2sqrt(d) with multiplicity Theta(N) cannot be canceled by k*O(sqrt(d)) and the principal/residual trace O(d). Its trace t is bounded integral by the same energy estimate; pass to a fixed integer t. If t=0, the preceding submacro_quadratic_pairs.md already excludes this regime without a sign condition on the small pair. Thus t!=0, and k=Omega(d^(3/2)) from the trace equation. Energy gives small roots' squared deviations O(d^(3/4)), and hence |p|,|q|~sqrt(d). The small pair is same-sign, by assumption and the macroscopic pair being mixed; therefore |T|~2sqrt(d), k=Theta(d^(3/2)). In the balanced macroscopic pair, its third power sum is 3dt+O(sqrt(d)); in the small pair W3=dT+o(d^(3/2)). The trace equation mt+kT=-d+o(d) then gives tr A^3/d^3->1+t. The triangle bound forces -1<=t<=0; since t nonzero integral, t=-1. In particular T>0, both small roots positive, and k/d^(3/2)->1/4.

## 3. Quantitative geometry and scales
The macroscopic polynomial is X^2+X-(d+B), B integer, initially B=O(sqrt(d)). Put V=p^2+q^2-2d and D=(p-q)^2. Energy and k=Theta(d^(3/2)) give V=O(d^(3/4)) and D=O(sqrt(d)), because |p-sqrt(d)|,|q-sqrt(d)|=O(d^(1/4)). The exact second moment, with residual r=o(sqrt(d)), gives
 m(2B+1)+kV=N alpha+(1+r)d-lambda^2-sum_res z^2=O(d^2).
Hence B=O(d^(1/4)). Put T0=lambda+sum_res z=d+o(d)+O(1); the trace equation is m=kT+T0. Dividing second moment by k*T and using k*T~d^2/2 yields
 V/T=-(2B+1)+O(1)=-2B+O(1).
Here the error from replacing m/(k*T) by 1 is O((|B|+1)/d).
The pair Newton identity is W3=T[d+(V+D)/2], while the macroscopic pair third sum is -3(d+B)-1. Thus
 tr A^3 =lambda^3+sum_res z^3-(2d+3B+1)m-d*T0+(m-T0)(V+D)/2.
Use 2m=N-1-r-2k, lambda^3=d^3+O(d^2), T0=d+o(d), B=O(d^(1/4)), V=O(d^(3/4)), D=O(sqrt(d)). This gives tr A^3=O(d^(11/4)). More precisely inserting V=-2B*T+O(sqrt(d)) gives tr A^3=-m B T+O(d^(5/2)); nonnegative triangles imply B<=O(1).

Each high-degree vertex v has zero-codegree leave degree ell_v=N-d^2-sum_{w~v}(deg(w)-d)<=N-d^2. Its incident original edges outside triangles are leave edges. Hence its incident triangle-edge count is >=d+1-(N-d^2)=(1/2+o(1))*d. Summing over high vertices gives tr A^3 >= N alpha [d+1-(N-d^2)], and alpha=O(d^(-1/4)).

Now E/d^3->3/2. For the mixed-sign pair of trace -1 and product -(d+B), its exact residual energy per pair is 2d+1+4B+2B^2=2d+o(d). Its macroscopic contribution divided by d^3 tends to 1. The r omitted nonprincipal eigenvalues contribute O(r*d^2)=o(d^3). Thus the positive pair contributes the remaining limit 1/2, and its exact energy is (V^2+T^2 D)/2. Since k/d^(3/2)->1/4, obtain (V^2+T^2 D)/d^(3/2)->4. Divide by T^2/d->4 and use V/T=-2B+O(1), with B=O(d^(1/4)), to conclude (4B^2+D)/sqrt(d)->1.

This proof uses actual graph moments and triangle capacity, and the prior zero-trace submacroscopic contradiction. It is not a proof of the full root or of nonexistence in the remaining scale regime. External novelty is not established.
