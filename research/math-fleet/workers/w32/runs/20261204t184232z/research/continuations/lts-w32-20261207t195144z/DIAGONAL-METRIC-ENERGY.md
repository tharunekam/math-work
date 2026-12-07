# Actual palette obstruction for diagonal rational metrics (research only)

Let A,B be coprime positive integers, Q(x,y)=A x^2+B y^2. Let S be any finite subset of [0,M] x [0,R] in Z^2, M,R positive integers, W=|S|, and K=|Q(S)|. The following is a bound for the actual image, not a necessary-residue envelope:
 E= sum_s |Q^{-1}(s) intersect S|^2
 <= W+4 M R tau(A) tau(B)/sqrt(A B) * (1+2 log L),
 L=max(1,2M,2R),
 hence K >= W^2/[W+4 M R tau(A) tau(B)/sqrt(A B)*(1+2 log L)].
Here tau is the positive divisor count. A second, sometimes sharper bound is
 E <= W+2 tau(B) sum_{d|A} T(floor(R/d)) T(floor(2R d/A)),
 T(X)=sum_{1<=k<=X} tau(k), T(0)=0.
The symmetric bound uses M and B instead, and tau(A). All logarithms natural.

Proof. Each unordered collision of distinct nonnegative pairs has a unique orientation x>x', y<y'. Set a=x-x', b=x+x', c=y'-y, d=y'+y. These four positive integers determine the collision injectively, with a<=M,b<=2M,c<=R,d<=2R and A ab=B cd. Coprimality gives B|ab and A|cd. Allocate B=B1 B2 with B1=gcd(B,a), B2|b, and A=A1 A2 with A1=gcd(A,c), A2|d. This works for arbitrary prime powers, not merely squarefree coefficients. For fixed allocation write a=B1 i,b=B2 j,c=A1 k,d=A2 l. Then ij=kl. The ranges are I=floor(M/B1), J=floor(2M/B2), U=floor(R/A1), V=floor(2R/A2).

For positive integers H,J let f_{H,J}(v) count positive pairs (i,j) in [1,H]x[1,J] with ij=v. Its second moment is at most HJ(1+2 log min(H,J)). Indeed, parameterize i=g s,i'=g t with gcd(s,t)=1; equality forces j=h t,j'=h s. For m=max(s,t), the number of ordered (s,t) is at most 2m, or exactly 1 at m=1. The choices of g,h are floor(H/m) floor(J/m), zero for m>min(H,J). Summing 1/m from 2 through the limit is at most log(limit). Empty boxes contribute zero separately. Cauchy-Schwarz now bounds sum_v f_{I,J}(v) f_{U,V}(v) by sqrt(IJUV)*(1+2 log L) <= 2MR/sqrt(AB)*(1+2 log L). Sum over the tau(A)tau(B) possible allocations. Each collision contributes two ordered pairs to E; W diagonal pairs give the claimed bound. Finally W^2<=K E by Cauchy-Schwarz.

For the one-sided bound allocate A=A1 A2 to c,d as above, write c=A1 k,d=A2 l. Then ab=Bkl. More generally for B=1, each (k,l) permits at most tau(kl)<=tau(k)tau(l) choices of (a,b). For arbitrary B use tau(Bkl)<=tau(B)tau(k)tau(l), giving the displayed one-sided bound. The symmetric version includes tau(A). This is an upper count for collisions, not an upper bound for K. Since T(X)<=X(1+log X) for X>=1, the one-sided bound is O(W+R^2 tau(A)tau(B)/A * (1+log(2R))^2); if A>R^2 no collision is possible at all, because c d=y'^2-y^2<=R^2. Symmetrically if B>M^2. Use the exact T bound or min of both energy bounds when convenient.

Application to balanced disjoint rational-metric masks. After a common denominator clearing and common positive scaling, a diagonal rational metric is Q with coprime integer coefficients. Define S as the set of all absolute coordinate differences across both colors. Each pin contributes at least n/4 distinct absolute vectors because each nonnegative vector has at most four sign realizations. Thus W>=n/4; K is exactly the complete squared-distance palette. If MR<=C n with M,R>=1, then log L=O(log n). The displayed bound excludes K=o(n/sqrt(log n)) whenever sqrt(AB)/(tau(A)tau(B)) is bounded below by a fixed positive multiple of sqrt(log n). In particular AB >= (log n)^(1+delta) for any fixed delta>0 suffices eventually, using the elementary divisor estimate tau(k)=k^{o(1)} uniformly. If MR/n is unbounded the exact bound still holds but the conclusion requires a proportionally stronger coefficient ratio. Denominator clearing may destroy the density assumption; no claim for arbitrary rational masks without it. If a span is zero the palette is injective on S.

This extends the preceding rank-two obstruction to the rational-metric degeneration at sufficiently large normalized coefficient product, including high-column-count compact masks and nonrectangular sparse subsets. It is not a uniform constant-discriminant bound, does not settle the balanced conjecture, and makes no novelty claim. The proof uses integer factorization and Cauchy-Schwarz only.
