# Logarithmic signed-orbit counting and optimal progression search

Generation 39, scoped continuation of SIGNED-ORBIT-LATTICE.md (W9061569/W103). The graph construction and the previous exact lattice proof are retained; the following is an arithmetic refinement, not an unrestricted forbidden-order theorem.

Let p=a²+ab+b² be prime, p=1 mod 6, 0<a<b, h=(p-1)/2, and 0<=L<=h. Use the preceding lattice coordinates u=ax-by, v=bx+(a+b)y. Set X=floor((a+2b)L/p). For integer x in [1,X], let
  f1=(ax-L)/b, f2=(1-bx)/(a+b), f3=(L+1-(a+b)x)/a,
  g1=(ax-1)/b, g2=(L-bx)/(a+b), g3=(p-L-1-(a+b)x)/a.
Then E(L) is the sum of max(0, floor(min g)-ceil(max f)+1). The shifts by one implement the strict inequalities at integral u,v.

## At most nine rational-envelope intervals

For each (i,j), choose the least index i attaining max f and least j attaining min g. Require f_i<=g_j. Each region is the intersection of [1,X] and finitely many affine half-lines: f_l<=f_i, strict for l<i; g_j<=g_l, strict for l<j; and f_i<=g_j. Clearing positive denominators gives integer inequalities Cx<=D, replacing D by D-1 for a strict inequality. For C>0 intersect with x<=floor(D/C); for C<0 intersect with x>=-floor(D/(-C)); for C=0 discard if D<0. Each region is consequently an integer interval, possibly empty. The regions are disjoint by tie-breaking and cover all x with real feasible vertical slices. If f_i<=g_j, floor(g_j)-ceil(f_i)+1>=0 (if no integer lies in the slice this is zero). If max f>min g there is no integer. No correction or enumeration of x is needed.

Write f_i(x)=(A x+B)/M and g_j(x)=(C x+D)/T. For the interval [ell,ell+n-1], its exact contribution is

 n + S(n,T,C,C ell+D) + S(n,M,-A,-A ell-B),

where S(n,m,a,b)=sum_{t=0}^{n-1} floor((at+b)/m), n>=0, m>0. This follows from -ceil(f)=floor(-f). Summing over the nine pairs gives E(L), even when some slices contain no integer.

## Signed Euclidean floor sum

Extract a=q_a m+a0 and b=q_b m+b0 with 0<=a0,b0<m, adding q_a*n*(n-1)/2+q_b*n. For the normalized sum put y=a0*n+b0, q=floor(y/m), r=y mod m. If q=0 the sum is zero. Otherwise a0>0; count the levels j=1,...,q in the floor values. The number of t in [0,n-1] with a0*t+b0>=mj equals n-ceil((mj-b0)/a0), which is nonnegative (possibly zero at the last level). Therefore
 S(n,m,a0,b0)=sum_{j=1}^q floor((a0*n+b0-mj)/a0)=S(q,a0,m,r).
Repeat the extraction. The positive modulus strictly decreases as in Euclid's algorithm, hence O(log p) arithmetic operations per floor sum (not bit complexity). The number of sums is bounded by 18. This proves O(log p) operations per query after finding a,b, instead of the earlier O(sqrt(p)) worst-case slice sweep. The norm representation cost is excluded.

## Invert the capacity without scanning

Each signed orbit contains three distinct representatives r1<r2<r3. Its contribution to E(L) is 1 on r2<=L<r3. When L increases by one, only the orbit of that representative can change; hence E(L+1)-E(L) is -1, 0 or 1, and L+E(L) is nondecreasing. Thus binary search finds the largest L satisfying L+E(L)<=(p-1-k)/2 in O(log² p) arithmetic operations. This gives the exact maximum progression length for the earlier matching criterion (exact within the stated progression surgery for p=7 mod 12, sufficient otherwise). It does not optimize unrestricted graph constructions.

A consequence of the prior uniform area estimate is the limiting capacity at degree fraction rho=k/p in (0,1): the maximal L divided by p tends to t(rho), where
 t(rho)=sqrt(2-rho)-1 for 2/9<=rho<1,
 t(rho)=1/2-sqrt(rho/8) for 0<rho<=2/9.
Indeed F(t)=t+(t²-max(0,3t-1)²)/2 is continuous and strictly increasing on [0,1/2], and the budget condition is F(t)<=(1-rho)/2 up to O(p^(-1/2)) uniformly. Solving on each segment yields the formula. For fixed rho bounded away from 0 and 1 the inverse has positive bounded derivative, so L=p*t(k/p)+O(sqrt(p)). This is written mathematics and applies only to the specific capacity test.

## Regression and limitations

The companion exact BigInt program signed_orbit_floorsum_audit.mjs compared against an independent orbit partition and difference-array sweep, not the previous lattice-slice count. Tested 1310 prime fields through 99907, 117813 length comparisons, 53914 degree-budget binary searches, and 126852 signed floor sums against brute force. Total 847485 nonzero-length count queries, 1794221 nonempty envelope intervals and 13002855 Euclidean iterations. All assertions passed in the connector JS runtime. No hosted replay, native Lean verification of this new theorem, independent review or root solution is claimed. Original owner and polarity attribution preserved.
