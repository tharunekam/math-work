# Density-sensitive short rainbow-cycle obstruction (no pruning)

Written elementary deduction, not Lean or stock acceptance. This extends LinearIncidenceShortCycles.md to the expansion factor b in the modular child, rather than only ordinary Hall deficiency.

Let m nonempty distinct labelled rows each contain exactly k distinct sites, with union of size s, and suppose two different rows meet in at most one site. Put B=m/s, H=B k. Assume B>=1 and k>=8. Write T,Q for unoriented simple alternating incidence cycles with respectively 3 and 4 distinct rows. If

    B^2 k^4 >= (64/3) m,

then

    Q + B k T >= B^4 k^8 / 3072.                        (1)

In particular, if m>b s for a positive integer b and b^2 k^4 >= (64/3)m, either Q >= b^4 k^8/6144 or T >= b^3 k^7/6144. This is a necessary condition for failure of expansion at factor b. It has a stronger threshold and explicit density powers relative to the previous b=1 obstruction.

## Proof

Let D=ceil(H). Split every original site of degree h into ceil(h/D) clones, partitioning its incident rows into groups of size at most D. No row loses incidences. There are at most s+mk/D<=2s occupied clones and all clone degrees h_x are at most D. Linearity (absence of two rows sharing two sites) is preserved. All rows still have k sites.

For the split incidence graph put S=sum_x h_x(h_x-1), and for row r put a_r=sum_{x in r}(h_x-1). Then sum_r a_r=S. By Cauchy-Schwarz, S >= (mk)^2/(2s)-mk = m k(H/2-1) >= (3/8)m k H since H>=8. In particular S/m>=3H.

Let L count length-four nonbacktracking incidence paths with ordered row endpoints. They have distinct row endpoints by linearity and are exactly of the form p,x,r,y,q with distinct sites x,y on r. Their count is

    L = sum_r a_r^2 - sum_x h_x(h_x-1)^2
      >= S^2/m - (D-1) S
      >= (2/3) S^2/m
      >= (3/32) m k^2 H^2.

The penultimate inequality uses D-1 < H <= S/(3m). This is a direct second-moment argument; no iterative pruning is necessary.

For each ordered row pair let L_pq count such paths. With P=sum_{p,q} L_pq(L_pq-1), Cauchy gives P>=L^2/m^2-L. The numerical hypothesis k^2 H^2 >= (64/3)m ensures L>=2m^2 and hence P>=(9/2048)k^4 H^4.

The exact identity in LinearIncidenceShortCycles.md, proved by distinguishing the first and last internal site of the two paths, gives

    P = 8 Q_split + 4 sum_{triangles C} sum_{x in C}(h_x-2)
      <= 8 Q_split + 12 D T_split.

Every simple triangle or quadrangle in the split graph projects to a simple cycle of the same length in the original graph. Adjacent sites along a row cannot coincide after projection because each row has exactly one edge to a given original site. In a quadrangle any opposite repeated original sites would force the two intervening rows to share both the repeated site and their common intermediate site, contradicting linearity. Triangle sites are all adjacent. Projection is injective because each original row-site incidence specifies its unique clone. Consequently Q_split<=Q, T_split<=T. Since D<=H+1<=(9/8)H, we obtain

    P <= 12(Q+D T) <= (27/2)(Q+H T).

Together these inequalities give Q+H T >= (1/3072) k^4 H^4, as claimed.

## Arithmetic and modular applications

For integer progressions with distinct positive directions d,e, the linearity condition holds if max(d,e)/gcd(d,e)>k-1 for every pair. In particular it holds for distinct prime directions >k-1. The phases and row locations are arbitrary. For cyclic progressions of directions <=n and modulus M>2(k-1)n, k>=8, distinct terms are automatic, and two common sites imply (i-j)d=(u-v)e modulo M for signed nonzero index gaps of absolute value <=k-1. The two sides differ in absolute value by at most 2(k-1)n < M, so the congruence is equality. The same direction-pair criterion gives linearity. Thus (1) applies to such modular witnesses directly, including arbitrary phases.

At k≈n^alpha, b≈n^beta, m<=n, alpha>0 and beta>=0, the numerical hypothesis holds for sufficiently large n whenever 4alpha+2beta>1. A deficient linear family must contain Q >> n^(8alpha+4beta) or T >> n^(7alpha+3beta). In particular if the integer-power expansion budget is alpha+beta=1/3 with 1/6<alpha<=1/3, the required quadrangle and triangle exponents are 4/3+4alpha and 1+4alpha respectively. This supplies a density-aware cycle target for the modular j=3 budget (constant factors and integer rounding require slack). A uniform simultaneous cycle upper bound strong enough to contradict these powers is not known here. General direction families with repeated intersections require additional treatment. No unrestricted polynomial saving, modular j=3 proof, root solution, or historical novelty is claimed.

The accompanying checker uses exact integer computations on finite incidence families, tests the direct path identity and convexity bounds, and evaluates affine-plane positive controls. Such tests are not a kernel certificate of the general proof.
