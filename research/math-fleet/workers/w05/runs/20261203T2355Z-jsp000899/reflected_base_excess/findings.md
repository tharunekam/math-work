# What equal-spoke counts can prove about the general problem

Let $P$ be a set of $n$ real planar points with no three collinear. Write $B_j$ for the number of unordered base pairs with exactly $j$ other sites on their perpendicular bisector. Only $j=0,1,2$ can occur. Let $m$ be the number of diameter endpoints, $g_p$ the number of positive distances from $p$, and $r_{p,d}$ the number of other sites at distance $d$ from $p$. Count isosceles triples by their apex, so an equilateral triangle contributes three. Then

$$
 W=\sum_{p,d}\binom{r_{p,d}}2=B_1+2B_2,\qquad
 B_2-B_0=W-\binom n2 .
$$

A counterexample can be reduced to an even set $n=2s+2$ with at most $s$ global distances. For a pin seeing at most $s$ classes, the least possible value of its contribution to $W$ occurs with one class of size 3 and $s-1$ classes of size 2. It is $s+2$. A pin that misses the diameter has at most $s-1$ classes and costs at least $s+5$ for $s\ge4$. Hence

$$
B_2-B_0\ \ge\ \tfrac32 n+3(n-m).
$$

Every base counted by $B_2$ gives an actual reflection, one that swaps its endpoints and fixes the two apices. Nonetheless both the proposed uniform bound $B_2-B_0\le3n/2$ and the diameter-adjusted strict upper bound are false. The failures occur at configurations satisfying the original distinct-distance conjecture.

## Counterexamples to the proposed incidence bounds

**The center of an odd polygon.** Take the regular $N$-gon and its center for odd $N\ge5$, so $n=N+1$. The center lies on no chord line through two vertices, because the polygon has no opposite pair. At each polygon vertex the other $N-1$ vertices occur in equal pairs. The distance to the center occurs once and is distinct from all chord lengths because $6$ does not divide $N$. Thus $W=N(N-1)$ and the number of distinct global distances is $n/2$. More directly, each base formed by two polygon vertices has two equidistant apices, the center and the unique vertex on that chord's perpendicular bisector. A base joining the center to a polygon vertex has no apex. This gives

$$
B_2-B_0=\binom N2-N=\tfrac12(n-1)(n-4).
$$

For $N=17$ the excess is 119 and the diameter-adjusted threshold is 30, with $m=17$. This is the construction in Theorem 3 of Erdős–Purdy (1976). Their theorem counts distinct isosceles triangles and explicitly corrects for equilateral ones in the relevant congruence class. The apex-counted formula above needs no such correction. Their elementary upper bound is $n(n-1)$ and the construction reaches its quadratic leading term. Nivasch, Pach, Pinchasi and Zerbib use the apex-counted convention and improve the upper bound under the additional condition of convex position. [Erdős–Purdy, Theorem 3, pp. 311–312](https://combinatorica.hu/~p_erdos/1976-43.pdf) · [Nivasch–Pach–Pinchasi–Zerbib, §§1–2](https://jocg.org/index.php/jocg/article/download/2937/2631/7290)

**Harborth's eight points.** The four outer square vertices and the four vertices of the inner square give $B_2=28,B_0=0$. Every unordered base reaches the two-apex capacity. There are four diameter endpoints, so the excess 28 exceeds the adjusted threshold 24. The example determines four global distances and each pin sees three. [Erdős–Fishburn, *Distinct distances in finite planar sets*](https://doi.org/10.1016/S0012-365X(96)00145-8)

**Xichuan's 42 points.** Place 21 sites on the unit circle at the even powers of $\zeta=\exp(\pi i/21)$, and 21 inner sites at $r$ times its odd powers, where $r=-(\zeta^{12}+\zeta^{-12})=2\cos(3\pi/7)$. The exact check gives 29 global distances and 20 at every pin, with $B_0=273,\ B_1=168,\ B_2=420$. Thus $147>126$, the diameter-adjusted threshold for $m=21$. Besides the two defining circles, every circle contains at most four sites because it meets each defining circle in at most two points. A high reflected-base excess therefore persists when no circle contains more than half the configuration. The reported diameter is the outer ring's largest chord; it exceeds $1+r$ since $0<r<1/2$ and that chord exceeds $\sqrt3$. [Xichuan, original construction](https://www.erdosproblems.com/forum/thread/1082)

The accompanying checker represents each complex site in the cyclotomic quotient ring of order 24 or 42. It verifies all squared-distance equalities and inequalities, tests every triple's imaginary determinant for nonzero, and counts the apices by each base directly. The checker uses no numerical tolerances. [Exact counts](known_families.json)

**Asymptotic obstruction with no circle near $2n/3$.** Consider two generically placed copies of the odd-polygon-plus-center construction, of even sizes $a$ and $b$, with $n=a+b$. Mixed collinearities can be avoided since each is a proper condition in the displacement and rotation of the second copy. Choose their circumcircles distinct, and avoid placing a site of one block on the other circumcircle. Each other circle holds at most two vertices from each ring plus at most two centers. Hence the largest circle has at most $\max(a-1,b-1,6)$ sites. The internal apex counts alone give

$$
 W-\binom n2\ \ge\ (a-1)(a-2)+(b-1)(b-2)-\binom n2
 =\tfrac12(a-b)^2-\tfrac52n+4 .
$$

Choosing $a=3n/5,\ b=2n/5$ for multiples of ten gives a quadratic excess despite the largest circle containing fewer than $3n/5$ sites. At $n=400$ the right side is 2,204, exceeding even the largest possible adjusted threshold $9n/2-6=1,794$. This is an illustration of the raw-count obstruction, not a small-distance configuration.

## A stronger necessary condition

The quadratic contribution of a heavily occupied circle can be removed without changing the counterexample lower bound. Define

$$
T=\sum_{p,d}\max(0,2r_{p,d}-3)
  =W-\sum_{p,d}\binom{\max(0,r_{p,d}-2)}2 .
$$

For $j=2,3$ the old and new contributions agree. A point having $g_p$ distance classes consequently contributes at least $2(n-1)-3g_p$, giving the exact necessary condition

$$
T-\binom n2\ \ge\ \tfrac32 n+3(n-m)
$$

whenever $n=2s+2$ and the global palette has at most $s$ values. This is stronger than the uncorrected reflection count. The basic affine minorant of the binomial count is present in the pinned-distance literature. Ágoston and Bhowmick's recent preprint also treats the diameter separately in deriving the unconditional lower bound $\lfloor n/3\rfloor+1$. [Nivasch–Pach–Pinchasi–Zerbib, Lemma 2](https://jocg.org/index.php/jocg/article/download/2937/2631/7290) · [Ágoston–Bhowmick, Theorem 1](https://borowiecki.dev/pdf/2611.25148)

| Configuration | $n$ | $m$ | $W-\binom n2$ | $T-\binom n2$ | Necessary threshold |
|---|---:|---:|---:|---:|---:|
| Regular 17-gon plus center | 18 | 17 | 119 | 14 | 30 |
| Harborth | 8 | 4 | 28 | 20 | 24 |
| Xichuan | 42 | 21 | 147 | 105 | 126 |

For the regular odd polygon plus center the adjusted excess equals $n-4$. For Xichuan the occupied circle sizes are 1, 2, 4 in a total of 42, 756, 42 bins, respectively, so the truncation removes exactly 42 witnesses. Every two-site deletion in the 42-point set was checked up to rotation within the two rings. The largest margin over the new threshold was $-59$. The unadjusted target $T-\binom n2\le3n/2$ still fails for both Harborth and Xichuan.

There is a concrete limit to the interpretation of $T$. If $U$ is the total number of singleton bins, then **exactly**

$$
 T=2n(n-1)-3\sum_p g_p+U.
$$

A universal strict upper bound by the last column would therefore assert
$\sum_p g_p>n(n-4)/2+m+U/3$. This is an average pinned-distance inequality nearly at $n/2$ per site. The three configurations tested above satisfy it; the present work gives no proof that arbitrary configurations do. A family in which every pin sees at most $n/2-2$ would already violate it, independently of global distances. Thus the truncation removes the demonstrated concentration failure but leaves a substantial geometric inequality, strictly stronger than what one needs to prove the global conjecture. Using the overlap of the palettes from different pins would preserve information that this statistic discards.
