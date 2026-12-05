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

## Higher degrees and the mixed-moment recurrence

The coefficient formula and its double-node Hermite evaluation remain valid for every a,b≥0 with r=a+b≤q−2. The shifted total degree is at most L+r≤3q−4, whereas all nonleading representations mentioned in the coefficient argument have total weight at least 3q−3. No weighted exponent reaches 3(q²−1). The Hermite order is 3+r, the power before subtracting the low monomial is again Q+1+a, and the derivative at a root is still its ath power. Repetitions still have multiplicity at most two. For fixed r≥1 an O(q^(r−1)) algorithm suffices: a contributing omitted set has to contain a singleton from the four tails, or both copies of a direction. The last condition fixes two omissions after choosing one of the Q−4 paired directions. An implementation listing both kinds must count their overlaps only once.

The mixed moments are also determined by the pure moments of each degree. This holds for the actual weights P and for each individual candidate template. Write M_(a,b)=Σ_s s^a s̄^b B(s), where B is one such system of weights, extended by zero off the template when necessary. The shift identity holds for a single block at its entering and exiting boundaries because the appropriate trace factor vanishes there. Multiply by s^a s̄^b, sum over nonzero s, and substitute u=xs on the shifted side. This gives
$
 (x^{-a}y^{-b}-1)M_{a,b}
  =(x^{-a-1}y^{-b}-x^L)M_{a+1,b}
   +(x^{-a}y^{-b-1}-y^L)M_{a,b+1}.
$
If a+b≤q−3, both forward coefficients are nonzero. For the second this follows by conjugating a putative equality, which would force q²−1 to divide L+qa+b+1. This is between 1 and q²−q−1. The first follows by symmetry. Starting with M_(j,0) for 0≤j≤r≤q−2 and solving successively for the columns b+1 determines every mixed moment through degree r. Thus comparison with the candidate span using all mixed moments gives exactly the same test as comparison using only the pure moments. This justifies using one further coordinate per degree.

## Every prime power from 7 through 199 admits a fifth-site integer ruler

Run `node verify-fifth-moment.cjs` beside verify-projection.cjs and quartic-extension-certificates.json. For the nonprime orders the checker reconstructs each quadratic extension using the archived coefficient, trace and norm data, enumerates the entire nonzero field and checks the generator has the full multiplicative order. It queries every prime power 5≤q≤199. Across all 57 fields it tests every primitive generator on F=0 outside G=0, compares the Hermite sums to independent sliding products, and checks the gap predictions against direct enumeration. There are 1,468 eligible generators. Of these 1,466 actually admit the window and every positive is certified. Degree two certifies 1,456 generators, including all 338 in the 13 nonprime fields. The cubic moment certifies eight further generators in q=37,103,127,157. The quartic moment certifies the remaining conjugate pair at q=19. The q=5 negatives both remain negative; degree four is outside the coefficient formula's range there. The q=7,8,9 quartic has no eligible primitive point.

The output also gives an explicit sorted integer Sidon ruler with q marks in [1,(q−1)²−5] for each of the 56 prime powers 7≤q≤199. At q=7,8,9 the checker searches the unrestricted Bose generators and finds, respectively,

- 1, 6, 8, 19, 20, 23, 29.
- 1, 3, 9, 22, 23, 26, 33, 38.
- 1, 2, 13, 17, 19, 26, 40, 45, 48.

The other 53 rows use qualifying quartic generators. Every resulting integer certificate can be verified without a finite field: check that the q marks lie in the interval and their q(q−1)/2 positive pair differences are distinct. Repeated positive differences are equivalent to a nontrivial collision of pair-sums. An independent Python replay checked exactly the prime-power index set and all 325,502 positive differences across these 56 rulers. The native field checker exited zero with empty stderr and 89,678 stdout bytes, SHA256 55470f82debc57b42feef194ae5e9dc51a6df5c107af99c7c17889c6ecd34b35. Every field count and each explicit integer ruler is in fifth-moment-results.json.

This gives the fifth-site lower bound throughout the indicated finite range. A uniform all-q primitive-point estimate for the fifth site and the full Erdős 30 estimate remain open.
