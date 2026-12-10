# Double-optimizer rigidity: classification of optimized equality histograms (G22)

This strengthens vacancy_reciprocity.md, using BOTH integer optimizers in optimized_defect.md. It concerns actual near-projective minimum-degree witnesses; it is not a universal H2 Ramsey forbidden-order theorem. W103 attribution preserved.

**Theorem.** Let t>=2 be fixed even, s odd with 1<=s<=t^2+1, and suppose that the histogram passes all previous optimized scalar necessary tests, with equality at some integer 2<=u<=t/2:
    Q(t,s,u)=(t-2u)(t-2u+2)/2.
Then for all sufficiently large even q a simple C4-free graph of order q^2+q+1-t with degrees q,q+1 and exactly (t+1)(q-t)+s degree-q vertices is impossible, except possibly (t,u,s)=(28,4,697). The exception is not claimed to exist. For t>=4 the established elementary degree cap makes the two-degree assumption automatic for min degree at least q.

## 1. Parameter classification

Write D=t/2. Equality gives
    s=4D^2+D-D^2/u-(D-1)u,
hence u divides D^2. If u=D then s=3D^2+D is even, impossible. Otherwise u<=D-1, and the previous scalar tests at u-1 and u+1, provided u>=3, give
    u(D-1)(u-1)<=D^2<=u(D-1)(u+1).
For u=2 the upper bound follows from the test at 3 (unless D=2, already excluded), so D^2<=6(D-1) and D<=4; D=3 violates 2|D^2, D=4 gives s=54 even. Thus u>=3 and D>=4.

Indeed the exact polynomial in the comparison variable w is
    Q(t,s,w)-(t-2w)(t-2w+2)/2
      =(w-u)((t-2)w-t^2/(2u)).
Using D^2/(D-1)=D+1+1/(D-1), the displayed inequalities imply
    u(u-1)-1<=D<=u(u+1)-2.
Put j=D-u(u-1). Then u divides j^2. The value j=-1 is impossible. Thus
    0<=j<=2u-2, h=j^2/u is an integer.
For odd u, s is odd exactly when j is even; for even u, s is odd exactly when j-h is odd. This follows by expanding D^2/u=u(u-1)^2+2j(u-1)+h. Consequently j=0 requires u odd, and j=u is forbidden. The values j=1,u-1,u+1 violate u|j^2. For j>0, j=2 forces u=4, j=3 would force u=3 or 9 and violates parity. The only positive j at u=3,...,8 are u=4,j=2 or 6: for u=3,5,6,7 squarefreeness forces u|j; for u=8 the possibilities j=4,8,12 all have even j-h; for u=4 the possibilities j=0,2,4,6 give exactly 2,6. Thus for j>0 other than u=4 we have u>=9, j>=4.

Define r=D-u>=1, b=t-u, F=s-1-t-tb, K=s-t^2-1+ub, A=2u-2-F. Direct expansion gives
    F=u-1-(u-1)j-h,
    K=u^2-u-1-(u-3)j-h,
    r=u^2-2u+j,
    A=u-1+(u-1)j+h.

## 2. Double-optimizer graph rigidity

At equality both p=r and p=r+1 attain the previous scalar maximum 2r(r+1). Retain the exact nonnegative supporting-line gap Dextra for each optimizer as in vacancy_reciprocity.md. The heavy-O case I=0 is excluded for large q by its strictly positive leading coefficient; the heavy-C case I=1 has strictly positive coefficients for R,ell,m-a (u>=3,p>=1). Therefore R,ell,m-a and BOTH extra gaps are bounded by constants depending only on the fixed histogram. The earlier concentration bound gives L_UO=O(1).

The clean-row proof of vacancy_reciprocity.md now gives a stronger conclusion: for a U row with eta=0 its surplus deviation f must satisfy BOTH
    f in {-r,-r+1} and f in {-r-1,-r},
so f=-r outside O(1) exceptional rows. For eta=1, f in {0,1}. Almost all H vertices have matched H neighbor and d_h=z_h-t=0 as before. Remove O(1) unclean rows, including neighbors in U of wrong-value U or H vertices, U vertices with a positive W neighbor, and U vertices having any O leave neighbor. Light C-degree bounds ensure all these removals have only O(1) affected U-edges. The resulting three types are T (eta=0,f=-r), V0 (eta=1,f=0), V1 (eta=1,f=1), with sizes
    |T|=2q+O(1), |V0|=Aq+O(1), |V1|=(t-2-A)q+O(1).
Indeed sum_U f=Fq+O(1), |U|=tq+O(1), Htot=(t-2)q+O(1), and A=t-2-(F+2r).

For a clean row with counts n,l0,l1 of neighbors of the three types,
    n+l0+l1=b+f-eta,
    -r n+l1=K+u(f-eta).
For a T row let m=n-u. Since b-r=D=r+u, these imply
    l1=K+r m, l0=r-K-(r+1)m.
For a V0 row,
    l1=K-u+r n, l0=2r+2u-1-K-(r+1)n.
Consequently V0 rows have at most one T-neighbor if K>2u-3, and at least one if K<0. All omitted rows and edges cost O(1) in reciprocity. These are actual adjacency conditions, not just another scalar supporting line.

## 3. Exact exclusion of every parameter class except one

**j=0.** Then K=r+u-1, r=u(u-2)>u-1. The inequalities l0,l1>=0 force m=-1, so every clean T row has l0=(u-1)(u-2) V0 neighbors. Every clean V0 row has at most one T neighbor (K>2u-3), and A=u-1. Reciprocity requires
    2(u-1)(u-2)<=u-1,
impossible for u>=3. This also gives a short independent proof of t=12, s=123, without the twelve-row dual.

**j>0.** Here u>=4 and j>=2. The bounds h>=1, j<=2u-2, h<=4u-7 imply
    K-r=u-1-(u-2)j-h<0,
    K+r=2u^2-3u-1+(4-u)j-h>=3u-2>0.
The forbidden values j=u-1,u,u+1 split the cases into j<=u-2 or j>=u+2.

If 2<=j<=u-2, then h<=u-3 by j^2/u<=(u-2)^2/u. Hence K>=3u-4>2u-3 and 0<K<r. The two T row equations force m=0 and l0=r-K. V0 rows have at most one T neighbor. Reciprocity requires 2(r-K)<=A. But
    2(r-K)-A=h+j(u-3)-3u+3>=u-8>0
for u>=9,j>=4. This excludes every such case except u=4,j=2.

If j>=u+2, then h>=u+4 and K<=1-u<0. Since -r<K<0, the T row equations force m=1 and l0=-K-1. Every clean V0 row has at least one T neighbor. Reciprocity now requires A<=2(-K-1). But
    A-2(-K-1)=2u^2-u-1+(5-u)j-h>=7u-4>0
for u>=5, by j<=2u-2 and h<=4u-7. For u=4,j=6, the same expression is 24>0. This excludes all remaining negative-K cases.

**The unique surviving scalar equality parameters.** u=4,j=2 gives D=14,t=28,r=10,s=697,K=8,A=10. The three-type aggregate constraints are genuinely consistent: T has local counts (4,2,8); V0 has (0,19,4) or (1,8,14); V1 has (0,16,8) or (1,5,18). Leading populations in that displayed order can be (2,6,4,0,16)*q, respectively; all pairwise reciprocity equations and the three population totals hold. This is a positive control for the abstract local equations, NOT a global C4-free graph or existence claim. Additional codegree or leave constraints are needed to exclude t=28.

Thus the complete optimized scalar equality boundary (odd s, 2<=u<=t/2, all previous tests pass) is impossible at all sufficiently large even q, with the sole unresolved histogram t=28,s=697. No assertion about strictly positive optimized slack, arbitrary growing t(q), arbitrary regular witnesses, or universal forbidden H2 orders. Full graph-level proof mathematical; auxiliary formalization checks the double-optimizer intersection, local row implications and coefficient arithmetic.
