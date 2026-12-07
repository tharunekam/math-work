# A Huxley bound for the signed two-prime contribution

Fix an interior centre x at which the Euler-ratio distribution has a finite positive derivative. Use the positive squarefree labels and moment weights of reduced-height-two-prime-successor-excess.md. Write R_B=φ(B)/B, T_B=1/(R_B−x), e_B=B/T_B, q=R_B T_B and V_j(B)=(log B/log T_B)^j/[e_B(log T_B)^2]. Consider genuine increasing two-prime continuations B→Br→Brp with offsets u=r−q>0 and v=p−F(r)>0, where F(r)=q+q(q−1)/(r−q).

Put α=131/416 and E(q)=q^(2α)(log q)^3. At each B choose any real U=U(B) with 0<U≤2q. For W≥4 the whole row

    U<u≤2U,      0<v≤1,      uv≥E(q)W

has total V_j(Brp) at most O_(x,j)(V_j(B)/log(2W)), uniformly for sufficiently large q. This holds for real x and includes both possible internal gcd classes. If a parent-dependent choice includes several U-dyads with individual thresholds W_i≥4, the sum of their reciprocal log(2W_i) bounds the combined normalized cost. Thus at a finite positive derivative any choice for which this sum tends uniformly to zero has o(S_j(X)) total terminal weight through the usual horizon X. In particular one adaptive dyad with W(q)→∞ is sufficient. With U comparable to q this reaches final offsets v of size q^(−77/208) times (log q)^3 W, up to constants. Fixed power improvements over the elementary −1/3 exponent occur in the interval between these exponents.

## Counting both primes

Use half-open dyads V<v≤2V with V≤1, and write X_0=UV/E. For an intersecting dyad X_0≥W/4. The bounded range X_0≈1 costs a uniform constant by the unsieved strip bound below. Assume X_0 large in the sieve argument. For positive integers d,e≤Z², with Z=floor(X_0^(1/16)), let A_(d,e) count integer pairs in this box with d|r and e|p. Uniformly,

    A_(d,e)=UV/(de)+O(e E).

The vertical count at a given r is floor((F(r)+2V)/e)−floor((F(r)+V)/e). It equals V/e plus the difference of the two centred fractional parts, with this identity valid at integer endpoints. The total constant term differs from UV/(de) by O(1).

For each of the two fractional sums put D=256de. Split all multiples of d into the 256e residue classes b modulo D. Write r=D(m+N)+b with N=floor((q−b)/D) and β=N−(q−b)/D. Thus r−q=D(m+β), −1<β≤0. Let M=floor(U/D). The actual integer m-range differs from M<m≤2M at O(1) indices per class. We have M≥4 uniformly for large q in this application. In fact D≤256X_0^(1/4)≤256(2q/E)^(1/4) while U≥E X_0. On the full dyad [M,2M] the phase is

    f(y)=(q+s)/e + A/[eD(y+β)],      A=q(q−1),     s=V or 2V.

Apply the corrected Chern formulation of Huxley's fractional-part estimate with five derivatives and T=A/(16eU). The requirement T≥M is essential. Here T/M≥256d A/(16 U²)≥4d(1−1/q) for U≤2q. For 1≤j≤5,

    M^j |f^(j)(y)| = j! A M^j / [eD(y+β)^(j+1)].

This is at least j!A/[2^(j+1)eDM]≥T and at most a fixed multiple of T, since y+β≥3M/4 and U<(M+1)D. For j=0 the reciprocal term supplies the lower bound, while (q+s)/e costs O(T) because U≤2q. The five upper constants may be chosen increasing. As MT≤q²/(4096 d e²), each fractional sum is O(q^(2α)(log q)^(18627/8320)). The 256e classes give the stated uniform error. The common horizontal stride enforces the corrected range even when e is much larger than d. [Chern, corrected Lemma 2.1*](https://doi.org/10.1017/S0004972720000349) · [Huxley, Exponential sums and lattice points III](https://doi.org/10.1112/S0024611503014485)

Apply a one-dimensional upper-bound Selberg square supported on d≤Z separately to the first and second coordinates. The coefficients have absolute value ≤1, the coefficient at 1 is 1, and the associated quadratic main term with density 1/[d_1,d_2] is O(1/log(2Z)). One explicit construction minimizes this form at fixed coefficient 1. Its minimum is 1/G with G=Σ_{l≤Z} μ²(l)/φ(l) ≫ log(2Z). Its squarefree coefficients are μ(d)d/(φ(d)G) times Σ_{k≤Z/d,(k,d)=1} μ²(k)/φ(k). The last expression has absolute value at most 1 by summing the coprime k together with all divisor factors of d in the definition of G. The coefficients vanish on nonsquarefree d. Both primes exceed Z on our range. After expanding the two nonnegative squares, the main terms multiply. There are at most Z⁴ coefficient tuples and each vertical least common multiple is ≤Z². Thus the prime-pair count is

    ≪ UV/log²(2Z) + E Z⁶.

After division by UV the error is O(X_0^(−5/8)). The argument also works with Z=1 on bounded X_0≥1, by enlarging the constant. Summing dyads from X_0≥W/4 costs O(1/log(2W)) because the values of X_0 double and Σ_{m≥0}(log(2W)+m)^−2 ≪ 1/log(2W).

## Returning to the original moment

Exactly e_(Brp)=e_Buv and T_(Brp)/T_B=rp/(uv)>1. On the allowed dyads r,p≪q² for q large since u≥E W and v≤1. The established cylinder bound T_B≪_x B log(2B) gives log B≫_x log q. Thus V_j(Brp)≪_(x,j) V_j(B)/(uv) uniformly at all parent heights. Each counted pair in a dyad costs at most O(V_j(B)/(UV)), and all omitted primality and ordering constraints only enlarge the count. For a true r<p and v≤1 the identity p=q+A/u+v gives u²<A+u, hence u≤q for q large (strictly u<q for the strict prime order). Consequently u≤T_B eventually, so all grandparents are eligible for the previously proved enlarged-parent moment comparison. T_B<T_(Br)<T_(Brp). At bounded q the condition r<p, v≤1 and u≥EW bounds both primes and all factors of B, hence gives a finite initial contribution. This proves the asserted horizon consequence by first truncating low q and then letting X grow. Inputs for the cylinder and enlarged-parent comparison are in the earlier branching and reduced-height two-prime papers.

## Two-dimensional exponent sets and every marked pair

Let τ=131/208. Introduce a=log u/log q and b=−log v/log q. On the compact triangle 0≤b≤a≤1, a−b≥τ+η with fixed η>0, every dyadic (u,v) cell meeting this region contributes O_(x,j,η)(V_j(B)/log²q) for large q. Indeed there X_0≥q^η/[4(log q)^3]. Each square of the exponent grid has area (log 2/log q)². For any parent-dependent subset K of the triangle, the normalized cost of all pairs with exponent pair in K is at most a constant times the Lebesgue area of its closed sup-norm neighborhood of radius 2log 2/log q. Take the union of the complete grid squares meeting K, which have disjoint interiors. In particular the bound tends to zero for any fixed compact area-zero K. The same conclusion holds for a moving set when the areas of these neighborhoods tend uniformly to zero. This gives a bound over all first-offset dyads simultaneously, including bands for log(uv)/log q with moving centres and widths tending to zero within the stated region.

There is an independent rank improvement using the companion power-cutoff comparison for positive cores. Mark any two primes r<p in an eligible terminal m, and set B=m/(rp), whether or not the primes are consecutive or maximal. Removing primes increases the Euler ratio, so all intermediate labels are positive. Write u,v,q as above. On 0<v≤1 and uv≥1, the ordering still forces 1≤u<q, r<2q, and p≤q+q(q−1)+1≤2q². Thus

    P⁺(B)≤P⁺(m)≤T_m=T_B rp/(uv)≪_x q⁴≤T_B^5

at all sufficiently large q. Every such B has T_B<T_m≤X. Finite positive derivative and the companion estimate for the *fixed exponent five* give a total V_j(B) cost of O_(x,j)(1+S_j(X)). At bounded q there are only finitely many contributing labels in this sector since T_m and all the terminal prime factors are bounded. Consequently all vanishing row estimates above also bound the weighted number of **all** marked pairs with those properties in the original terminals. A terminal with several qualifying pairs contributes once per pair.

In particular fix c∈(0,1) and W(p)→∞. Sum V_j(m) once per pair r<p|m with r≥cp and

    p²/x≤T_m≤p^(493/208) / [(log p)^3 W(p)].

The resulting sum is o(S_j(X)) whenever the true moment sum diverges. No restriction on the other prime factors, apart from ordinary eligibility of m, enters this assertion. To see this put Q_m=1+xT_m and y=rp/(r+p−1). Exact elimination gives q=y Q_m/(Q_m+y−1) and v=p(p−1)/(p+xT_m). Since Q_m≥1+p² and c p≤r<p, these show q≍_c p, u=r−q≍_c p and 0<v≤1. For the lower bound on u use r−y=r(r−1)/(r+p−1). Thus uv≍_(c,x) p³/T_m and its lower bound exceeds E(q) by a factor tending to infinity uniformly as q→∞, since 3−131/208=493/208. Only O_c(1) first-offset dyads are needed per core because u/q is bounded above and below. The marked-pair estimate follows.

The arithmetic replay evaluates the strip in two different ways at six rational q, including every shifted dyadic endpoint and the first five derivative inequalities at both ends of each interval. Separately, the marked-pair replay certifies four 1,038-bit primes of the form k·2^1024+1. Its witnesses obey a^((p−1)/2)≡−1 mod p. For every prime divisor ℓ the order of a mod ℓ has 2-adic valuation 1024, so ℓ≥2^1024+1>√p and the candidate itself is prime. The examples have an unmarked prime larger than both marked primes and have uv strictly below q^(2/3) and above four times E(q). They are finite illustrations at constructed centres. No property of the derivative at those centres is assumed or established by the arithmetic tests.

Smaller products uv and unrestricted two-dimensional exponent regions remain open. The registered Erdős question has no checker verdict from this work.
