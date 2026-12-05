# Centered cubes and exceptional Sidon sums

Let A be a finite subset of an abelian group invariant under a reflection ρ(x)=t−x. No divisibility assumption on t is needed. Call a cube based at x with nonzero directions h,d,g centered under ρ if 2x+h+d+g=t. Repeated directions and overlapping vertices are allowed unless properness is specified.

There is such a cube in A **if and only if two different unordered pairs from A have the same sum s≠t**, with repetitions in each pair allowed. Given a+b=c+d=s, with {a,b}≠{c,d}, take lower vertex a and directions t−s, c−a, d−a. Each is nonzero: the two pairs cannot share an entry. The vertices are a,b,c,d and their reflections, with possible repetitions, and the asserted centering follows by substitution. Conversely, from a cube at x take a=x, b=t−(x+h), c=x+d, d'=x+g. The pair sums a+b and c+d' both equal t−h. The nonzero second and third directions ensure these are different unordered pairs.

Consequently a centered-cube-free A is Sidon at every sum except t. Let n=|A|>0 and e=|{x∈A:2x=t}|. There are n(n+1)/2 total unordered pairs, and exactly (n+e)/2 pairs summing to t. Distinctness of all remaining sums gives

    n² ≤ 2|A+A|−2+e.

For any finite cube-free set S in an ambient finite abelian group G and any t, apply this to A=S∩(t−S). The bound uses the actual sumset of this reflection slice; in particular |A|²≤2|G|−2+e when A is nonempty. In odd-order groups e≤1. This gives a square-root upper bound on all reflection intersections of an arbitrary cube-free cloud. For S⊂[0,N] in the integers, it gives |S∩(t−S)|²≤4N+1.

## Proper centered cubes and all odd graph maps

When G is finite of odd order, A is reflection invariant, and n=|A|, there are at least n⁴/|G|−16n² oriented centered cubes with eight different vertices. Cauchy–Schwarz gives at least n⁴/|G| ordered additive quadruples a+b=c+d. The eight sites above fail to be distinct only if one of the four variables is fixed by ρ, two variables are equal, or two are reflections. There are four fixed-point conditions and twice six pair conditions. Each removes at most n² tuples. For a fixed-point condition its unique candidate is determined because doubling is bijective, and any two of the remaining variables determine the third. For an equality or a reflected equality substitute into the additive equation; in each case two variables determine the rest, including the cases a=c or a=t−b. The construction from each surviving ordered quadruple gives a different oriented cube since the lower vertex and three ordered directions recover a,b,c,d.

In particular graph sets of odd functions f:F_q^d→F_q^r, f(−x)=−f(x), have at least q^(3d−r)−16q^(2d) proper centered cubes. No degree assumption is imposed. For q odd and d>r they always have a centered cube with nonzero directions: setting n=q^d gives n²>2q^(d+r)−1 already for q≥3. Their cube-avoidance exponent 1/2 is stronger than the exponent 2/3 for general cubic polynomials in [PolynomialGraphCubeBarrier.md](PolynomialGraphCubeBarrier.md).

The exponent 1/2 is attainable: in F_q² take the centrally symmetric hyperbola H={(x,x⁻¹):x≠0}, q odd. Every nonzero translate intersects H in at most two sites. For a translation (s,t) with s,t both nonzero the equations give a quadratic t x(x+s)=−s. If just one of s,t vanishes the intersection is empty. Any two-dimensional face with two nonzero directions in an odd-order group uses at least three different sites, since a two-element set cannot contain a nonzero translated pair in both orders. Thus the lower face of a nonzero-direction three-cube cannot fit into H∩(H−h). The symmetric set H of q−1 points is cube-free.

It also gives reflection-symmetric cube-free subsets of every cyclic group Z/m of size Ω(sqrt(m)). Take an odd prime q comparable to a sufficiently small multiple of sqrt(m), represent both hyperbola coordinates by centered digits in [−(q−1)/2,(q−1)/2], and encode (x,y) by x+Ly with L=2q+1. All encodings have absolute value <m/8 and are closed under negation. Every modular four-site face equality lifts to an integer equality whose first-coordinate discrepancy has absolute value at most 2(q−1)<L. It then holds in both F_q coordinates. A modular cube would therefore give a graph cube with the same nonzero-edge property.

The JavaScript validator exhausts all 16,380 reflection-symmetric subsets of the odd cyclic groups from order 3 to order 25, checks the exact equivalence against direct centered-cube enumeration, and checks translate intersections on twelve finite-field hyperbolas. The unrestricted integer root remains open.
