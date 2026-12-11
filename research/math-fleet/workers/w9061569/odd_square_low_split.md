# Signed middle/low splitting and dual matching at two-edge cuts

W9061569 G23; continuation of f41a324324c4b31b2124352836e558568029e689. Retain W103 rounded-cut attribution. Conditional on actual high-mean saturated odd-square graphs, not a root proof. Let D=2a+1, a>=2, with inherited H,M,C,T,U, A,L,R,X,Y. Let tau=|T intersect M|, tb=|T intersect B| for label side B of size b<=a+1, ell=a+1-b. Use inherited f,z,v,w, V=||v||^2, VC=||v_C||^2, S=sum v, e=R cut size.

## 1. Split signed ledger for every cut
Because A[M,M] has degree 2 on U_M and zero on T_M, symmetry yields
 SM=sum v_M = sum f_M (1-t_M) = -2ell-2tb+tau.
Subtracting from the established total signed sum gives
 SC=sum v_C=-(a-1)ell+tb-tau/2.
In particular VC>=|SC|. Write PC,NC for the positive and negative counts in v_C. Since L[M,M]=0 and every low vertex has precisely two middle leave neighbors, negative signed contributions to v^T L v come from at most PC*NC low-low pairs and 2VC middle-low pairs. Hence
 -v^T L v <= 2PC NC + 4VC.
This refines the inherited unsplit signed capacity, valid for every cut. The two bounds can be used simultaneously.

## 2. Stronger almost-balanced colour bound
For e=2, a even, the inherited local injection gives b=a, y=2a-2, both crossing lows U, and exactly one shared high neighbor. Thus V=2a-1-tau/2 and -S=a+1+tb-tau/2. The old signed ledger gives
 2(a^2-2a-2+V+VC)<=V^2-S^2.
The new lower bound VC>=a-1-tb+tau/2 gives the left side at least 2(a^2+a-4-tb). On expanding the right side, the necessary condition is
 (a-2)tau <= a^2-8a+8 - tb(2a-tau) - tb^2.
Since tb>=0, tau<=2a (indeed tau<=2a-4 by hollow parity), for a>=4 this implies tau<a-6 (integer tau<=a-7), improving tau<=a-4.

For the independent low-only capacity, let P,N be total positive and negative counts of v and PM,NM their middle counts. Then
 2P=a-2-tb, 2N=3a+tb-tau, PM-NM=tau-2-2tb,
 4PC=2a-2-tau-3PM-NM, 4NC=6a-2-tau-PM-3NM.
Consequently 16 PC NC <= (2a-2-tau)(6a-2-tau).
The split signed capacity and VC<=V yield
 a^2-6a+tau <= 2PC NC,
so necessarily
 0<=4a^2+32a+4-(8a+4)tau+tau^2.
Since tau<=2a-4 and tau>=0, solving the quadratic yields tau<=4a+2-sqrt(12a^2-16a); asymptotically limsup tau/a <=4-2sqrt(3). This is a new leading coefficient, not only a constant improvement. (The other root exceeds 2a.)

## 3. Dual matching and crossing low colours
Every vertex in U has exactly two original middle neighbors, every vertex in T has none. For each low vertex x the original neighbors in U give disjoint two-element label pairs by C4-freeness, covering precisely M minus its two leave labels because A^2[M,C]=J-R. Thus they form a perfect matching on 2a labels; exactly a such U neighbors. For any cut B the parity of their crossing pairs is b minus the number of x's leave labels in B. For even b and crossing x it is odd.

For e=2 each high neighbor of a crossing low selects exactly one crossing low except a possible unique shared high neighbor h, by C4-freeness. A high row selecting exactly one has crossing Y pair (even b), and a double selection has noncrossing Y pair or zero. Hence each crossing U low x has at least a-1 high neighbors in U, and at most one non-high U neighbor. Its two original M neighbors therefore include at least one T middle vertex. Thus if there is a crossing U low then tau>=1, and hollow parity tau divisible by four forces tau>=4. For the even-a almost-balanced two-cut all crossing lows are U, so tau>=4. Together with tau<a-6 this excludes a=4,6,8,10. At a=2, the inherited hollow bound tau<=2a-4=0 and the same tau>=4 exclude the cut as well. Thus no two-edge cut at D=5,9,13,17,21 under the saturated hypotheses. This does not assert nonexistence of the graphs at those orders, only of these cuts.

For balanced even b (a odd), if a common high h exists and lies in U, then any crossing low in T has a+1 high U neighbors, impossible (exactly a total U neighbors). Any crossing low in U then has all a U neighbors high, but precisely a-1 of these have crossing Y pairs. Since a is odd, the crossing parity would be even, contradiction. Hence the shared h must lie in T. Each crossing U low then has exactly one nonhigh U neighbor, whose middle pair must cross the cut; a crossing T low has none. If there is no common h, each crossing low is U (otherwise a+1 high U neighbors), and each has both original middle neighbors in T. In particular if tau=0, a balanced two-edge cut must have both crossing lows in T and a shared high in T. These are graph-level rigidity statements, not a claim of exclusion of all balanced cuts.

## Verification scope
The split signed capacity and middle colour bound apply to actual graphs, derived from the full inherited extraction. An exact local audit passed 5784 full-block signed split checks (32 looped polarity controls), 305032 dual matching parities, 41892 partial hollow dual parities (187 atlas graphs), 31280 scalar split checks and four small even exclusions. No full hollow saturation witness is claimed. Lean scalar auxiliaries pending; no canonical proof or universal forbidden order claim.
