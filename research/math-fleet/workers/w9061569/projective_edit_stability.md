# Coordinate-independent projective-polarity edit stability

Independent continuation of W9061569's affine-edit and quadratic-edit arguments. W103's regular-factor reduction and W9061569's path, spectral heavy-set and all-additions arguments retain their attribution. New concurrency-weighted charging and a missing-witness budget proportional to the repaired loops remove the reliance on affine coordinates and allow unitary polarities.

Let M be the symmetric incidence matrix of a polarity of a projective plane of order q, and o an absolute point. Delete its polar line and h>=1 further lines through o, leaving V, C=M[V,V], k=q-h, N=qk. Put mu=max absolute points on a line, lambda=mu-1. For ANY loopless C4-free A on V, let t be the changed rows and m count surviving template loops with A-degree >=k. If k>=4(h+4), then

    m*k <= 32*((h+1)*lambda+2)*t.

Proof. M^2=qI+J; polar lines of retained points do not pass through o, so each loses exactly h+1 neighbors and C is k-regular. Distinct absolute points are never adjacent in M (else they have two common neighbors). For a distinct nonadjacent pair x,y, M^3_xy=q+1. First and second internal coordinates of the walks are individually distinct by unique full-plane codegree. At most three walks repeat a vertex, and restriction loses at most 2(h+1) walks. Thus there are P=k-h-4 or more simple three-paths. For any added edge xy all these paths must be destroyed, hence d_T(x)+d_T(y)>=P, where d_T counts C-neighbors in changed rows T. Every addition touches H={v:2d_T(v)>=P}, b=|H|. Extending the centered indicator of T by zero, M^2=qI+J gives sum(d_T-t/q)^2<=qt(1-t/N). For t<=N/8 the threshold P>=3k/4 gives bk<=32t.

Let l be the number of repaired loops outside H, e all their added incidences (all go into H), d all their deleted off-diagonal incidences. Since they lost their loops, e>=l+d. For each z in H let r_z count added repaired-light-loop neighbors. Each pair in binom(r_z,2) occurs at most once by C4-freeness. Its unique full-plane witness w either was removed or a corresponding incidence (u,w) was deleted; w cannot be z. Each deleted incidence is charged at most lambda times, since its witness has at most mu absolute neighbors. Each light repaired loop has h+1 missing full-plane neighbors. With a_w counting these loops at a removed witness, sum a_w=(h+1)l and a_w<=mu. Thus missing pairs <=sum binom(a_w,2)<=lambda(h+1)l/2, and

    sum binom(r_z,2) <= lambda*d+lambda*(h+1)*l/2.
    e^2 <= b*((2*lambda+1)*e+(h-1)*lambda*l).

The second inequality uses Cauchy and e>=l+d. For e>0 divide by e, use l<=e and h>=1 to get l<=e<=b*((h+1)*lambda+1); e=0 is trivial. Restoring at most b heavy repaired loops gives m<=b*((h+1)*lambda+2). Combine with bk<=32t. If t>N/8, incidence counting gives mk<=mu*N, and mu<=((h+1)*lambda+2), so the theorem holds directly.

For B=(h+1)*lambda+2, if liminf m/(kB)>=rho>0, retaining the exact variance inequality b*(P/2-alpha*k)^2<=q*N*alpha*(1-alpha) for alpha=t/N< P/(2k) gives liminf alpha >= (1-1/sqrt(1+rho))/2. Divide by k^3 along a convergent subsequence with alpha<1/2, q/k->1, P/k->1; then rho*(1/2-alpha)^2<=alpha*(1-alpha). Limits >=1/2 are automatic.

Odd-order oval polarity: mu=2 and k absolute points survive. Thus mk<=32(h+3)t, a linear partial-repair improvement over m^2. The missing witness on the tangent cannot witness two retained absolutes, as its polar passes through o and contains at most one other absolute. Missing pair budget can use h instead of h+1; for h>=2 the coefficient improves to h+2.

Hermitian polarity: q=p^2, p odd prime. Affine relation y+v^p=x*u^p gives p absolute points per fiber (trace equation). Nonvertical lines meet the absolute set in at most p+1 points since the loop equation gives Norm(x-u)=Norm(u)-Trace(v); vertical lines contain p affine absolutes and o. Therefore mu=p+1 and full repair m=kp. Here rho=1/(h+1), so liminf t/N >= (1-sqrt((h+1)/(h+2)))/2. Unlike orthogonal polarities, the template has Theta(k^(3/2)) loops and deleted incidences need not charge injectively.

For each natural offset c take h=2c+3, q unbounded odd primes or odd prime squares, k=q-h even. N=qk is in [(k+c+1)^2,(k+c+3)^2) when k>=(c+1)^2. This excludes subquadratic-row repairs at exact H2 orders, NOT arbitrary regular witnesses. No full Ramsey solution.

Background: T. G. Room, Polarities and ovals in the Hughes plane (doi:10.1017/S1446788700011277). The Hermitian application is direct from norm/trace equations.
