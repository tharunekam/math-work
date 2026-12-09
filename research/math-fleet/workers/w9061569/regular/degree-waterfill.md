# Optimized nonnegative incidence weights (Erdős 552(ii))

Independent continuation, not a proof of the canonical H2. W103's cut/regular-factor work and W18/G16's global degree/leave concentration retain attribution.

## Finite theorem
For an actual simple C4-free graph on N vertices with degrees g_i>=2, adjacency A and leave L, set S=sum w_i, Q=sum (g_i-1)w_i^2 and H=sum g_i w_i for nonnegative weights w. Cauchy-Schwarz and A^2=J+diag(g-1)-L give H^2<=N||Aw||^2=N(S^2+Q-w^T Lw)<=N(S^2+Q).

There is a unique tau in (0,max g_i) with tau=sum (g_i-tau)_+/(g_i-1), by strict monotonicity and continuity of the difference. Then F=tau^2+sum (g_i-tau)_+^2/(g_i-1)<=N. Indeed choose w_i=(g_i-tau)_+/(g_i-1), so S=tau and H=S^2+Q=F>0; cancel F. Conversely H<=tau*S+sum(g_i-tau)_+ w_i and weighted Cauchy-Schwarz gives H^2<=F(S^2+Q) for all w>=0. Thus F is the exact maximum ratio H^2/(S^2+Q). Equality F=N in an actual graph forces Aw constant and w^T Lw=0 for the optimizing weights. Every two distinct vertices with degree>tau then have a common neighbor. Friendship graphs achieve equality: the center of degree D has weight D-1, leaves weight 1, every row sum of Aw is D, and L is empty.

## Asymptotic histogram theorem
At N=k^2+(alpha-1)k+O(1) with minimum degree >=k->infinity, degrees satisfy (k-1)g_i<=N-1, so integer excesses J_i=g_i-k are uniformly bounded. Pass to any subsequence with a limiting empirical histogram J. For nonnegative f(J) with E f=1, use these weights (normalized by their empirical mean) in the finite inequality and divide by N^2. Cancel k^2 and divide by k to get 2E[J f]-(alpha-1)<=E[f^2].

Let t be the unique real number with E[(J-t)_+]=1. Pointwise 2(J-t)f-f^2<=(J-t)_+^2, with equality only at f=(J-t)_+. Thus the entire family is equivalent to
    2t+E[(J-t)_+^2]<=alpha-1.
If E[J]-1<=min supp J, this simplifies to 2E[J]+Var(J)<=alpha. For regular J=0 it is only alpha>=0, not an H2 contradiction.

## Strict separation from degree-only indicator tests
For subset fraction p and mean excess jbar, the limiting indicator test is p(2jbar-alpha+1)<=1. The maximum over all subsets is E[(2J-alpha+1)_+]. These do not use the actual leave or integer-rounded cuts.

For every integer m>=4 set alpha=2m-1, with masses 61/100,29/100,1/10 at J=0,m,m+1. The mean beta=(39m+10)/100 satisfies beta<=alpha/2 and j+beta<=alpha on the support, the prior G16 concentration restrictions. All indicator tests pass: the maximum is 49/50. But t=m-30/13 and positive weights are 30/13 and 43/13 on the two high classes. The optimized expression is 2m-2+3/130>alpha-1. Thus no actual graphs can approach these histograms. The strict separation survives o(1) perturbations of proportions. For m=c+2 with c>=2, the order N=(k+c+1)^2 lies in the exact canonical H2 band for every even k; the argument excludes irregular histograms at arbitrarily large such degrees, not every graph at any order.

## Low-leave mass refinement
For alpha=2m-1 and 0<eta<1, G16 concentration says r_i/k converges in empirical probability to alpha-J-beta, nonnegative on the support. If a positive limiting mass has r_i<=eta*k, it comes from a single integer class j with 0<=alpha-j-beta<=eta. It must be the largest support class (any larger integer would have negative limiting leave), so beta<=j and 2j>=alpha-eta>2m-2, implying j>=m. The entire J>=m tail has mass <=1/2 by the indicator condition since 2J-alpha+1>=2. Thus limsup low-leave fraction<=1/2, improving G16's (m-1)/m when m>2.
If equality holds, the class m has mass 1/2 and no higher class occurs. The normalized indicator f=2 at m and zero elsewhere attains equality in the weighted bound, so it equals (J-t)_+ on the support, t=m-2 and all other J<=m-2. If the low-leave threshold tends to zero, beta=m-1, forcing all other J=m-2. At fixed eta the other half has conditional mean >=m-2-2eta.

## Audit and scope
Exact Python audit: 39 actual graphs, 33 irregular, 23 equality controls (including 20 friendship graphs); 6,243 codegree checks, 8,083 weighted rows, 1,591 unweighted subset checks, 97 strict limiting histogram examples. Two actual punctured affine controls have order 3743 and 3793, with algebraic codegree uniqueness. The finite histograms at k=1,000,000, m=4,10,100 pass a uniform exact bound for all degree-only indicator subsets and fail F<=N. Complete local audit and result JSON reproduced byte-for-byte. Their SHA256 values are e39a8cb5acedbfd29290c07b03b908cac845d5a74fe3545b74677087b51d0473 and d958c3b267df45bb45012ac1d24d829fa722f68bd0d1df10062f973516e8cdda. Replay: python erdos552_degree_waterfill_audit.py | cmp - erdos552_degree_waterfill_audit.json. Lean candidate is four scalar/finite-sum lemmas only; no kernel acceptance asserted. The exact H2 and root remain open.
