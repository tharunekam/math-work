# A second-moment test for a fifth extra empty site

For a prime power q≥5, take a primitive x in F_(q²) with conjugate y=x^q, on the quartic F=0 and outside G=0 specified in bose-primitive-quartic.md. Put Q=q+1, L=2(q−1), w=y/x, and let P(s)=∏_{0≤i<L}(1−Tr(s x^i)). Let S be the trace-one exponent ruler. A nonzero value P(s) supplies a length-L empty window. We give an O(q)-operation field certificate for a length-(L+5) empty window of this ruler, hence q≤h((q−1)²−5). The certificate can vanish. It yields finite results below and leaves open the uniform fifth-site assertion.

## Two candidate blocks

Write z̄=z^q. For D=L+1 or L+5 define d=x^D and z_D=(1−d̄)/(d−d̄). Both denominators are nonzero, since neither D is divisible by Q. This phase satisfies Tr(z_D)=Tr(d z_D)=1. It is the unique intersection of these two independent affine trace equations.

Suppose for a contradiction that the longest empty run is at most L+4. The secant identities on the quartic rule out every pair of successive occupied sites enclosing precisely L+1, L+2 or L+3 empty sites. Each such pair would have an occupied site strictly between it. A maximal empty run contributing to a length-L phase must therefore have exactly L or L+4 sites. Each length occurs at most once by the Sidon property. The only possible starts from a run bracketed at distance D are s_j=z_D x^j for 1≤j≤D−L.

A surviving block has all interior factors 1−Tr(z_D x^k) nonzero for 1≤k<D. In particular, if a denominator or numerator in the following short recursion vanishes, discard the corresponding candidate block. For each remaining candidate put b_1=1 and
$$
 b_{j+1}=b_j\frac{1-\operatorname{Tr}(x^L s_j)}{1-\operatorname{Tr}(s_j)}
 \qquad(1\le j<D-L).
$$
On an actual block the ratios P(s_{j+1})/P(s_j) equal b_{j+1}/b_j, by cancellation of the L−1 common factors. Define V_D=Σ_j b_j (1,s_j,s_j²,s_j s̄_j). The four-coordinate moment
$$
 M=\sum_{s\ne0}P(s)(1,s,s²,s\bar s)
$$
must lie in the span of the surviving V_D over F_q, and therefore in their span over F_(q²). Rank increasing after adjoining M, even after projection to the first three coordinates, proves the claimed fifth site by contradiction. This also treats an empty set of candidate blocks.

## Computing all four moments in O(q) operations

For a,b≥0 with a+b≤2, write M_(a,b)=Σ_{s≠0}s^a s̄^b P(s). Expand ∏(1−x^i U−y^i V) and substitute U=s,V=s^q. In the product after multiplying by s^a s̄^b, every exponent is A+qB with A,B≥0 and A+B≤2q. Among positive multiples of q²−1 reachable in this range, only q²−1 occurs and it has the unique representation (A,B)=(q−1,q−1). Indeed the next representation of q²−1, or the minimal weight representation of 2(q²−1), has total weight 3q−3>2q. The exponents are less than 3(q²−1). The zero exponent contributes only for a=b=0. Summing over the multiplicative group introduces the factor q²−1=−1 in the field.

Put H={Q−4,Q−3,Q−2,Q−1}. The directions w^i, for 0≤i<L, are two complete cycles of the Qth roots of unity missing one copy of the four directions indexed by H. Let O denote a set of a+b omitted sites, and form the node multiset B_O=(w^h)_{h∈H} concatenated with (w^i)_{i∈O}. If h_j denotes the complete homogeneous symmetric polynomial, coefficient extraction gives
$$
 M_{a,b}=-[a=b=0]-(-1)^a w^{-5}
       \sum_{|O|=a+b}x^{-\sum O}h_{q-1-b}(B_O).
$$
Indeed (1−T^Q)² has constant term one and no terms in degrees 1 through Q−1. Dividing by the missing and omitted factors (1−w^i T) leaves the complete homogeneous coefficient of degree q−1−b. The sign, including the choice of q−1−b directions from the original factors, is (−1)^a for odd q and is immaterial in characteristic two. Also x^(L(L−1)/2)=w^(2q−3)=w^(−5).

The displayed homogeneous coefficient is the divided difference of order 3+a+b at the nodes B_O of the polynomial T^(Q+1+a)−T^(1+a). The subtracted monomial has degree less than 3+a+b. This polynomial is zero at every node and has derivative r^a at r, since r^Q=1 and Q=1 in the field. No node occurs more than twice. Hermite interpolation at these nodes therefore gives the coefficient explicitly as
$$
 \sum_{r\text{ double}}\frac{r^a}{\prod_{u\in B_O,\ u\ne r}(r-u)}.
$$
The product retains all copies of the other nodes. For each double r the polynomial (T−r)∏_{u≠r}(T−u) has the required zeros and vanishing derivatives at the other double nodes; normalizing its derivative at r gives the indicated contribution to the leading coefficient. In particular, M_(0,0)=−1, a single omission contributes only from H, and pairs contribute only if at least one omitted site is in H or the sites are j,j+Q for 0≤j<Q−4. There are O(q) such pairs.

## One unresolved scalar sum

The three moments with a+b=2 share a single q-dependent sum. Put λ=x⁻¹ and N=(xy)⁻¹=λ^Q. For 1≤h≤4 let c_h=w^(−h), D(T)=∏_{h=1}^4(T−c_h), d_h=c_h^a/D'(c_h). Omitting j,j+Q for 0≤j≤Q−5 contributes N λ^(2j) (w^j)^a / D(w^j). Omitting the singleton Q−h and either copy of j contributes (1+N)N λ^(j−h)d_h/(c_h−w^j). Omitting two singletons gives six further terms with bounded exponents after λ^Q=N and w^Q=1 are applied.

The partial fraction T^a/D(T)=Σ_h d_h/(T−c_h) and the substitution k=j+h turn the two sums over nonsingleton directions into
$$
 \sum_{h=1}^4 N d_h c_h^{-1}\lambda^{-2h}
    \sum_{k=h}^{Q-5+h}\frac{\lambda^{2k}-(1+N)\lambda^k}{w^k-1}.
$$
Every inner sum differs by at most three omitted terms from
$$
 T_q=\sum_{k=1}^{Q-1}\frac{\lambda^{2k}-(1+N)\lambda^k}{w^k-1}.
$$
The omitted exponents are bounded distances from the two ends, and reduce to rational expressions in x,y of uniformly bounded degree. Hence each second-degree moment is a bounded rational expression in x,y plus a bounded rational multiple of T_q. For z=λ^k its summand is z z̄ (z−1−N)/(z−z̄), whose trace is z z̄=N^k. Consequently T_q+T̄_q=Σ_{k=1}^{q}N^k=N as N has order q−1>1. The remaining coordinate of T_q is not evaluated. No uniform nonvanishing or primitive-point estimate is claimed.

## Exhaustive check in 44 prime fields

Run `node verify-fifth-moment.cjs` beside verify-projection.cjs. The checker considers each primitive generator of the quadratic extension of each prime field with 5≤q≤199 whose trace and norm satisfy F=0 and G≠0. It compares the four Hermite sums against a separate enumeration of products over every nonzero phase, constructs the two block templates, and compares the rank certificate against the true longest empty length. It examined 1,130 qualifying generators. There were 1,128 actual successes and 1,118 certificates, with zero false positives. The ten true successes missed by the test consist of two generators each for q=19,37,103,127,157. For q=5 the two qualifying generators both fail the fifth-site conclusion. For q=7 there are no qualifying generators. In this experiment the fourth coordinate supplied no additional certificates. The results for each field are in fifth-moment-results.json.

The finite support and the rational rank criterion are ordinary mathematics. This note neither supplies an all-q improvement nor a proof of the full Erdős 30 statement.
