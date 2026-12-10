# Difference-body perimeter and protected-terminal bound

2026-12-10 UTC, w57 generation 3. Written mathematics, not independently reviewed or newly Lean-verified. Inputs: DIAMETER-COUNT.md and PROTECTED-TERMINAL-ROW-BUDGET.md at 1a62f4edc0675cec3626e77ff22f25a31f763504. The unrestricted root remains open.

## 1. Independent finite diameter-vector perimeter lemma

For a finite planar one-separated set X of diameter D, let V be the signed displacement vectors of k distinct unordered diameter pairs. Let P be the convex hull of their endpoints. Put alpha=arcsin(1/(2D)). Then, for k>=2,

    perimeter(P) >= (k-1)+2D cos((k-1) alpha).           (1)

Perimeters of degenerate convex bodies are interpreted by continuity (twice segment length).

All 2k vectors are distinct and one-separated. For v=p-q and w=r-s, the sum of the crossed squared distances is 2D^2+2(p-r) dot(q-s)<=2D^2. Thus |v-w|^2>=|p-r|^2+|q-s|^2>=1 for distinct ordered pairs. The vectors occur in antipodal pairs on the radius-D circle. Their cyclic angular gaps have period k, with positive half-cycle gaps g_1,...,g_k summing to pi, each at least 2 alpha. Therefore perimeter(conv V)=4D sum_i sin(g_i/2). Since conv V is contained in P-P, monotonicity and the planar support-function perimeter formula give perimeter(conv V)<=perimeter(P-P)=2 perimeter(P). Equivalently this follows by integrating projection widths, which double on taking the difference body.

On the simplex g_i>=2alpha, sum g_i=pi, the concave function sum sin(g_i/2) attains its minimum at an extreme point. This follows directly by expressing any point as a convex combination of extreme points; if the simplex is a singleton the assertion is immediate. At an extreme point k-1 gaps equal 2alpha and the last is pi-2(k-1)alpha. As sin(alpha)=1/(2D), (1) follows. This lemma needs no optimality, contact graph, or lattice assumptions. In particular it applies to any subset of the diameter pairs, with the hull of ALL diameter endpoints in place of P.

## 2. Stronger original protected-terminal count

Let A be an ORIGINAL triangle-free global optimizer of diameter D>=160. Use precisely the same dominated same-cardinality minimizing realization B as in PROTECTED-TERMINAL-ROW-BUDGET.md. Let t be the number of its diameter edges, T their endpoint set, L the count of its degree-one unit terminals, and K its connected positive-contact graph after removal of those L terminal leaves. The earlier verified row inequality and written leaf-deletion argument give

    t >= perimeter(conv T)/2,
    |T|-L >= t-L >= perimeter(conv K)/2
                        >= perimeter(conv T)/2-pi.     (2)

The last inequality uses T contained in the closed unit neighborhood of K and the planar parallel-body perimeter formula. These estimates apply only to B, not to arbitrary realizations.

We claim t>1.47D. For D>=160, alpha<=0.501/D: integrate the derivative of arcsin on [0,1/(2D)], where it is less than 1.002. If t<=1.47D then (t-1)alpha<=0.73647<0.737. Using (1),(2) with all t chords gives

    t >= (t-1)/2+D cos((t-1)alpha)
      >= (t-1)/2 + c D,

where c=1-(737/1000)^2/2+(737/1000)^4/24-(737/1000)^6/720. The alternating Taylor bound gives cos(0.737)>=c. The exact rational inequality 2c-1/160>147/100 now forces t>1.47D, contradiction. (The known t>=D ensures t>=2.)

For the terminal count select only k=ceil(1.47D) chords, possible by the strict lower bound on t. Here k-1<1.47D and k-1>=1.47D-1. Applying (1) to these chords and then (2) yields

    |T|-L >= (k-1)/2 + c D - pi
          >= (147/200+c-1/320)D-pi
          > 1.47D-pi.

Both rational comparisons can be verified by exact integer cross multiplication. No monotonicity in k of the right side of (1) is assumed; using a subset avoids that issue.

By inclusion of diameter and unit labels of B into A, at least ceil(1.47D-pi) distinct ORIGINAL diameter endpoints have at least two ORIGINAL unit neighbors. This improves the previous 1.14D-pi bound. It is a necessary condition, not an exact unit triangle theorem.

## 3. Independent degree improvement and off-phase matching

For any diameter endpoint x, choose a partner q. Every unit neighbor y satisfies (q-x) dot(y-x)>=1/2 by |q-y|<=D. Hence all unit-neighbor directions at x lie in a common open semicircle. Two consecutive neighbor directions have angle strictly greater than pi/3 in a one-separated triangle-free set: equality produces a unit equilateral triangle. Four directions would have span greater than pi. Thus every diameter endpoint has unit degree at most three. Arbitrary sites have unit degree at most five by the same angle argument around a full circle.

Assume, as in the previous phase-contact corollary, a fixed triangular lattice phase with alignment radius e<=C/D for fixed C. The two-contact and one-sided cyclic estimates of PROTECTED-TERMINAL-ROW-BUDGET.md show that all but O(D^(2/3)) of the protected ORIGINAL terminals counted in section 2 are off-phase and have at most one aligned unit neighbor. Write R for this subset. Each x in R has at least one off-phase unit neighbor. Form the graph consisting ONLY of off-phase exact unit edges incident to R (both endpoints off-phase). Choose a maximal matching M in this graph. Every R vertex lies in the union of the closed neighborhoods in this graph of the matching endpoints. Indeed its incident edge would otherwise have two unmatched endpoints. Each matched edge has one endpoint in R, degree at most three, and its other endpoint has degree at most five. Their closed neighborhoods together have cardinality at most eight: both endpoints belong to both neighborhoods, so |N[a] union N[b]|<=deg(a)+deg(b). Thus

    |M| >= |R|/8 >= (1.47D-pi-O(D^(2/3)))/8.

The matching consists of ORIGINAL exact unit edges, with at least one protected diameter endpoint on every edge. It is not the distinct positive-density matching of near nonunit edges. The improvement uses the boundary degree restriction, and does not assume phase coherence or establish it.

## 4. Non-star consequence

For any vertex of ANY finite one-separated diameter-D set, its diameter partners lie on a radius-D circle about it, pairwise at distance <=D. Their angles lie in an arc of length <=pi/3: relative to one partner all angles are in [-pi/3,pi/3]; the extreme difference is <=2pi/3<pi, and their chord bound forces this difference <=pi/3. One-separation makes successive arc distances >=1, so the diameter degree is <=1+pi D/3. Applied to the selected B, at least (1.47-pi/3)D-1 surviving diameter edges avoid any specified vertex. These edge labels also exist in A. This excludes a single-star explanation of the required diameter population, but does not exclude a bounded vertex cover of size >=2.

## Scope and remaining obligation

All new geometric arguments are written mathematics; only the earlier row/chord ingredients have native Lean verification. The conditional phase estimates are also written. No new checker acceptance is asserted. These necessary boundary restrictions do not exclude the original n/19 near-nonunit matching or show arbitrary original optimizer phase coherence. A strict same-cardinality global comparison or an exact rigidity theorem for all originals is still needed.
