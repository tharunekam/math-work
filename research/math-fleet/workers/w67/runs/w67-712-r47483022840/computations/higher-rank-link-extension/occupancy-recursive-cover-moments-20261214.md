# Complete-shadow near-minimum multiplicity rigidity and sharp parent moments

Root Erdos712.erdos_712 remains IN_PROGRESS. This is the independent repeated-fibre lower construction, not the foreground upper bound or signed marked census.

## All-rank rigidity (odd r, t>=3, q=r+t)

Let H be a simple t-uniform complete-shadow cover. For every (t-1)-face F let e_F=d_F-1>=0 and D=sum e_F. For each A of size i=t-3 define D_A=sum_{F sup A} e_F. Every (t-2)-face B has D_B=2 m_B-(r+2), positive odd because r is odd. There are N=r+3 immediate supersets B of A, and sum D_B=2 D_A. Also D_A=3 m_A-binomial(N,2). Define h as the smallest integer >=N/2 congruent to -binomial(N,2) mod 3, and h' as the smallest integer >=(N+4)/2 in that residue class. Thus D_A>=h. If a face F has e_F>=2, then every A of size t-3 contained in F has two immediate supersets B contained in F with D_B>=3; hence D_A>=h'. Double counting gives sum_A D_A=binomial(t-1,2) D. In particular, whenever h'>h and
binomial(t-1,2) D < binomial(q,t-3) h + binomial(t-1,2)(h'-h),
all faces have e_F<=1. This improves the local overlap cap to Q=0 in this regime.

## All-rank third-parent-moment bound for multiplicity at most two

Write b_j for the histogram of (t+1)-sets containing j marked t-sets, M_h=sum_j binomial(j,h)b_j. M_1=(q-t)m; M_2=D when e_F<=1, since every pair of marked blocks with union a parent intersects in a unique repeated face. For each (t-2)-face B the link graph on the remaining r+2 labels has edges corresponding to marked t-blocks containing B. Its vertex degrees are d_{B+v}, all 1 or 2. A triple of distinct marked blocks in one parent intersects in exactly one B of size t-2 and corresponds to a triangle of this link graph; conversely every link triangle gives such a triple. Triangles are disjoint components, using three degree-two vertices. Therefore M_3<=sum_B floor(D_B/3). For odd r, D_B is positive odd, floor(D_B/3)<=(D_B-1)/2. Summing yields M_3<=((t-1)D-binomial(q,t-2))/2.

## Exact nine-fibre minimum cover optimizer for every positive clock tuple

q=9,t=4,r=5,m=25 gives D=16, h=5,h'=8. The rigidity condition is 48<54; every repeated face is double, not triple, so the previous Q<=10 becomes Q=0. Point excesses D_v are 5 for eight vertices and 8 for one distinguished vertex, since their sum is 48 and they lie in 5+3*N. Pair excesses are odd >=1, and the sum of pair excesses incident at v is 2D_v. Every pair includes a low point, forcing D_B=1 or 3. The graph of pairs with D_B=3 has one vertex of degree four and eight vertices of degree one: a four-edge star and a matching of two edges. M_3<=6 by the general bound.

Four distinct marked blocks in a five-set share one point v. For each of the other four points w, the link of {v,w} contains a triangle, forcing D_{vw}=3. Thus v must be the distinguished degree-four point and the five-set must consist of its four neighbors and itself. There is at most one four-subset of marked blocks with this property: five marked blocks in a five-set would force all five vertices to be degree four (apply the argument to each choice of four blocks), impossible. Hence M_4<=1 and M_5=0.

An explicit attaining cover (labels 0..8) is:
0123 0124 0134 0157 0168 0234 0256 0278 0358 0367 0458 0467 1258 1267 1356 1378 1456 1478 2357 2368 2457 2468 3456 3478 5678.
Direct enumeration: 68 faces once, 16 twice; b=(12,107,4,2,1,0), M=(126,125,16,6,1,0). This simultaneously attains all upper bounds. The earlier positive binomial expansion g_j=sum_h binomial(j,h)a_h has a_h>=0 for every positive occupancy-profile clock tuple. The complete-shadow contribution from distinct children is fixed by m. Consequently the explicit witness globally maximizes the exact score over all 25-block complete-shadow covers on nine labels for EVERY fixed positive rate tuple, not only the pinned rates. This does not optimize over larger minimal covers, incomplete shadows, rates or all Turan constructions.

At the prior rates (371,63000,194040,158760,17280000), independent exact Fraction evaluation reproduced the old floor 53954293959189929355086079371651157781464077021567/10^50 and gives new floor 53957180245841628383050917488947136207875711167695/10^50. The density remains below Sidorenko's 369/625. The witness was obtained by a finite binary feasibility search, but global restricted optimality follows from the preceding moment proof, not solver status. No kernel claim for the new combinatorial theorem.
