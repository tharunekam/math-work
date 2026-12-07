# Reduced rational height in genuine two-prime successor sums

Let x=a/b∈(0,1) be reduced, and assume the ordinary Euler law has finite positive derivative at x for the horizon claims. Put R_j=φ(j)/j, T_j=(R_j−x)⁻¹ on positive squarefree labels, V_k(j)=(log j/log T_j)^k T_j/[j(log T_j)²] and U_j=V_1(j)+V_0(j)/4. S_k(X) is the original horizon sum of V_k. In any true path B→A=Br→m=Brp, P⁺(B)<r<p primes, write q=Q_B=1+xT_B, u=r−q>0, v=p−Q_A>0 and g=gcd(rp,r+p−1). Put g_B=gcd(B,φ(B)) and d_B=B/g_B, the reduced denominator of R_B. The statement is about all grandparents in the indicated region, with no restriction on height, supports, comparability or number of parents.

For a fixed C>0 the generic sector g=1, v≤C/r² is empty once q is sufficiently large and d_B/q² is smaller than a constant depending only on x,b,C. For the complementary congruence g=r, equivalently p≡1 modulo r, consider the entire genuine signed range 0<v≤T_A, T_m≤X, with q above the usual starting bound. For all sufficiently small fixed η>0,

    limsup_(X→∞) [Σ_{d_B≤ηq², p≡1 mod r} V_k(m)]/S_k(X)
                           ≪_(x,b,k) sqrt(η).                          (1)

Thus d_B=o(q²), uniformly on any selected family, gives o(S_k) throughout this congruence class, including arbitrarily small offsets and all branching first primes. The same holds for U and before fixed-moment layer-cake transfer. In particular a positive signed subtotal from bounded v in this family needs earlier reduced denominators on the quadratic scale or higher. This part treats rational centres. The real-centre result below removes complete sectors using only reduced denominators, and gives a separate one-sided numerator test.

## Exact divisibility of the terminal defect

The positive integer b e_m=bφ(Brp)−aBrp is a multiple of g_B. When r divides p−1 it is a multiple of r g_B, since r does not divide B and e_m’s numerator contains r in both summands. Also e_m=e_B u v, e_B=B/T_B. For generic v≤C/r², the ordering gives r≍_C q, u≤q+O_C(1) as in branching-two-prime-determinant-rows.md (blob 53269b858b9ed1f9c359193d8ca6d392191d2c17). Therefore g_B/b≤e_m≪_(x,C)B/q². This proves the emptiness assertion, including the u<1 case. It uses the reduced denominator, not the size of the unreduced label B.

## A uniform determinant multiplicity for the congruence sector

For any 1≤K≤sqrt(q), without a child horizon and for g=r, the whole row with v≤K has

    Σ V_k(m) ≪_(x,b,k) K (d_B/q²) V_k(B)                              (2)

for sufficiently large q, with a constant independent of K. To check this uniformity, use the earlier reduced rational s/t=rp/(r+p−1)>q and a'=1/[t(s/t−q)]=r/(uv). For u≥1 the bound u²<q(q−1)+Ku gives r≤3q and p≪q² uniformly. The determinant identity gives

    t²(s/t−q)=v[r(r−1)+uv]/r² ≤2K

eventually, since u≤r and K≤sqrt(q). In an a'-dyad T≤a'<2T, there is at most one pair with t<T by one-sided Farey spacing and injectivity of s/t in ordered prime pairs. The other denominators obey t≤4KT. For 2^i T≤t<2^(i+1)T they give fractions in (q,q+2^(−i)/T²] spaced by at least 2^(−2i−2)/T². Thus their number is O(2^i), whose sum for 2^i≤4K is O(K), uniformly; using one common spacing for the whole dyad would lose an extra factor K.

As in the determinant packet, there is at most one a' larger than a fixed constant times q², since t≪q². For the remaining pairs a'≥t/(2K)≥1/(2sqrt q) and a'≪q². The exact T_m=T_Brp a'/r then lies between c_x q^(3/2) and C_x q⁶. Consequently V_k(m) is comparable, with constants independent of K, to

    [(1+log B/log q)^k/(e_B (log q)²)] a'/q.

The uniform dyad count O(K) gives a sum ≤O_(x,k)(K) times its largest individual term by geometric summation. Restore the single outlier. If u<1 there is at most one r and at most two primes p of the indicated class at 0<v≤K, since their spacing r>q≥K. This proves the same sum-to-maximum inequality including that portion.

For every actual term, even the outlier or u<1, q<r<p and Q_A=p−v with v≤sqrt(q) give T_m=p(p−v−1)/(xv)≫_x p^(3/2). Thus log m/log T_m≪_x1+log B/log q and log T_m≫log q. Since e_m≥r g_B/b, each term is at most

    O_(x,b,k)((1+log B/log q)^k/[q g_B(log q)²]).

On positive parents, log B≥log q−O_x(log log q) by the cylinder bound and log T_B=log q+O_x(1). Therefore the last display is O_(x,b,k)((d_B/q²)V_k(B)), proving (2).

## Summing all true parent and grandparent labels

For fixed K the first prime r in every v≤K term obeys u≤q+O(K)≤T_B for sufficiently large q, since x<1. The grandparent B then lies in the enlarged root sum, with T_B<T_A<T_m≤X, P⁺(B)<r≤Q_B+T_B. On d_B≤ηq², (2) costs at most O(Kη)(S_k(X)+o(S_k(X))) by enlarged-to-original moment equivalence. Finitely many bounded starting scales do not affect the limit: bounded q and u≤q+O(K) bound r and the prime factors of B; finite actual B,r and v≤K give finite p. For v≥K the progression estimate of the determinant packet bounds the total through X by (O(1/K)+o(1))S_k(X) when summed over all true intermediate parents A, even without a d_B restriction. Choose K=η^(−1/2), fixed before X→∞. Its hypothesis K≤sqrt(q) holds off finite starting scales. These estimates prove (1).

A related absolute finite statement uses an unreduced height condition. At any rational x of bounded upper density, if B≤q²/(log q)^ε for fixed ε>0 then the complete (1) determinant sector from the previous packet, v≤C(g/r)² with fixed C, has finite total weight. The generic part is eventually absent. For the congruence part the individual and maximum estimates above cost O_(x,b,k,C)(1/[q(log q)²]) per B because log B≤2log q. In each dyad Q≤q<2Q the relevant B have P⁺(B)<r≪Q and R_B in x+(0,O(1/Q)]. Bounded upper density gives Σ_B1/B≪_x(log Q)/Q: use the prefix through a fixed multiple of Q, suppress marks through Q² at fixed positive cost, bound the independent remaining mean loss by O(Q⁻²), and remove the Mertens prefix factor. Hence there are O(Q(log Q)^(1−ε)) such B. Their total dyadic O((log Q)^(−1−ε)) is summable. This argument is only for the bounded determinant cutoff; the all-v congruence estimate is the relative statement (1).


## Global upper for a growing two-step defect, at every real centre

For the complete genuine congruence class p≡1 modulo r and any fixed M≥1, at every candidate finite positive derivative,

    limsup_(X→∞) [Σ_{u v≥M, 0<v≤T_A, T_m≤X} V_k(m)]/S_k(X)
                              ≪_(x,k) M^(−1/2).                        (2a)

This contains every actual grandparent. Indeed for 0<v≤K≤sqrt q in this class, the exact telescoping kernel is

    V_k(m)/V_k(B)=(1/(uv))(r_m/r_B)^k(z_B/z_m)² ≪_(x,k) 1/(uv).

In this display r_j denotes the normalized logarithmic label height, not a prime. The bound holds even when u<1 and the new p is very large: log T_m≫log p, p>r>q, log B≥log q−O_x(log log q) and z_m≥z_B; hence the ratio of normalized heights is bounded above independently of K. The earlier uniform O(K) sum-to-maximum on arbitrary subsets (proved above without using rational x) gives an outgoing O(K/M)V_k(B). Such B are admissible for the enlarged root sum once q is large, as already checked. For v≥K the complete genuine congruence sum costs (O(1/K)+o(1))S_k by the progression inequality. Taking K=sqrt M proves (2a). Thus a nonnegligible congruence sector can retain bounded v and bounded product uv=e_m/e_B after discarding arbitrarily small proportions. No individual boundedness assertion about all the offsets is implicit.

In particular the whole congruence class satisfying

    d_m² ≤ D q r p log(2d_m)                                          (2b)

has o(S_k) total for every fixed D. On uv≤M one has T_m=T_Brp/(uv)≫_x qrp/M, so (2b) implies d_m≪_(x,D,M)sqrt(T_m log T_m). The terminal dispersion proof just below gives o(log log X) at each fixed D,M. On the remaining pairs use (2a) and then let M grow. In this class d_m divides d_B p, since the factor r removed from m's denominator divides p−1. Also r≍q at fixed v≤K; to compare (2b) with the product criterion below it suffices that r>q, which always holds. Thus (2b) in particular covers the earlier product bound (3) and can retain additional parents when more factors cancel from the denominator.

## The product of two reduced denominators at an arbitrary real centre

Let x now be any interior point at which the full law has finite positive derivative. Write R_m=c_m/d_m in lowest terms, g_m=m/d_m and h_m=c_m−x d_m>0. Hence e_m=g_m h_m. For each fixed D>0 and moment degree k, the complete genuine congruence class g=r restricted by

    d_B d_m ≤ D q² log(2d_m)                                          (3)

has total o(S_k(X)) through X. The generic g=1 class with v≤C/r² has the same conclusion under (3) for each fixed C. This assertion has no condition on rational approximation to the centre, no height cap, and no width restriction on the cloud of actual parents. It shows that these sectors can retain a nonnegligible contribution only beyond every fixed multiple of the displayed reduced-denominator scale.

Indeed g_m is divisible by g_B, and by r g_B in the congruence case, by exactly the same totient-factor divisibility used above. Fix 0<η<1. On actual children for which h_m≥d_B/(η q²), use 1/h_m in place of the rational denominator b in the individual weight argument. This costs at most O_(x,k)(η)V_k(B) per possible maximum. The determinant bound for every chosen subset with v≤K then costs O_(x,k)(Kη) per unit of grandparent weight. The progression bound through every A still handles v≥K globally. As before K=η^(−1/2) gives a limsup ratio O_(x,k)(sqrt η) for these congruence terms. For generic v≤C/r², the upper bound e_m≪_(x,C)B/q² and lower bound g_m h_m≥g_B h_m instead show these terms are impossible for sufficiently small η.

On the rest of (3),

    (R_m−x)d_m² = h_m d_m < (D/η)log(2d_m).

Thus d_m≪_(D,η)sqrt(T_m log T_m) for large T_m, by the increasing function d²/log(2d). The all-centres-denominator-dispersion.md proof shows a bounded number (depending on D,η,x) of these positive terminal labels per dyad H<T_m≤2H. In detail, the sharp finite-density rank estimate 2^ω(m)≫_x log T_m from prime-intensity-tilt.md, together with squarefreeness, makes all reduced numerators divisible by one power of 2 comparable from below to log H. Distinct reduced fractions with the displayed denominator cap are separated by ≫_(D,η,x)1/H. Distinct squarefree Euler labels have distinct fractions, and their interval has length O(1/H). On this bounded list each V_k(m)=o_(x,k)(1/log H) uniformly. For m>T_m² the exponential in V_k absorbs fixed log powers uniformly. Otherwise log m≪log H, and the ordinary derivative gives T_m=o(m log T_m) uniformly: the cylinder prescribing m through H³ has mass ≫1/(m log H), its independent tail lies within H^(−3/2) of R_m with probability tending to one, and the maximal mass of any such shrinking rescaled interval inside x+O(1/H) is o(1/H) by the flat derivative tangent. This argument can use the H³ prefix since m≤T_m²≤4H². Therefore the exceptional sum is o(log log X) for fixed D,η and all fixed k, including U. Since S_k(X)≫_x log log X for each fixed k at a finite positive derivative, let η decrease to zero to prove (3). This invokes the earlier denominator-dispersion argument for the small terminal list. The new point is the two-prime transfer to the product d_B d_m, even when both denominators individually exceed their usual lower thresholds.

There is an accompanying exact one-sided phase test. Set M_m=2^max(0,ω(m)−2) or take any other known positive integer divisor of c_m. Then h_m≥Δ_x(m):=M_m(1−{x d_m/M_m})>0, using the strict convention that the next multiple is a distance M_m above a lattice point. On d_B≤η q² Δ_x(m) the same O(sqrt η) congruence upper and the small-η generic emptiness follow directly. More strongly the proof used the actual h_m: if d_B/q²→0 and significant mass is outside this upper, its exact numerator must be the first admissible multiple above xd_m, within a distance tending to zero along a suitable diagonal. For fixed η the exceptional displacement threshold is d_B/(η q²).

## An optional real-centre approximation condition

For an arbitrary interior real x and integer D≥1 let b_x(D) be the least positive denominator b for which some integer a satisfies |x−a/b|≤1/(2bD). Such a choice exists by Dirichlet approximation at denominator bound 2D; take reduced a/b, as reducing can only strengthen admissibility. For an actual terminal let c_m/d_m=R_m in lowest terms. At any finite positive derivative, (1) holds with the sum restricted instead by

    b_x(d_m) d_B ≤ η q².                                                (4)

Its constant now depends only on x,k. Also for fixed C, sufficiently small fixed η forces the generic g=1, v≤C/r² part of (4) to have O_(x,k,C)(1+log log log X) total. At rational x the unrestricted earlier formulation remains available without exceptions.

Indeed for each nonexceptional terminal R_m≠a/b at b=b_x(d_m), rational spacing and the approximation imply

    |R_m−x|≥1/(2b d_m),      e_m≥gcd(m,φ(m))/(2b).

The terminal gcd is divisible by g_B always and by r g_B in the congruence class. Apply the preceding individual bound with 2b in place of the rational-centre denominator. In the congruence sector with v≤K its factor b d_B/q² is ≤η for *each* terminal of (4). The determinant comparison was valid for every subset at fixed B, so summing its O(K) multiple of the maximum costs O(Kη)V_k(B). Different terminals may use different approximants. For v≥K the uniform progression argument is unchanged. In the generic sector the same defect bound forces b d_B≫_(x,C)q². The only exceptions are those with R_m equal to the selected approximant.

## Terminal fractions which are themselves a very close approximant

At an arbitrary centre of bounded upper symmetric density, for every fixed C₀>0 the total genuine V_k of positive labels m with R_m−x≤C₀/d_m², T_m≤X, is O_(x,k,C₀)(1+log log log X). This estimate in fact holds without restricting P⁺(m) when z_m is bounded below. In particular it includes all the exceptions above with C₀=1/2, each with its full true weight. The ordinary rooted sum counts each ordered terminal only once.

For a self-contained rank bound let n=ω(m) and list its primes in increasing order with partial products D_i, D_0=1. The finite-upper-density cylinder gives |R_D−x|≥c_x/[D log(2D)] for every positive-gap squarefree D, including bounded ones after changing the constant. For every partial product D_i≤sqrt(T_m) this lower bound is much larger than 1/T_m once T_m is large, uniformly in D_i. Since R_(D_i)≥R_m>x,

    c'_x/[D_i log(2D_i)] ≤ R_(D_i)−R_m ≤ n/p_(i+1)

up to and including the step first crossing sqrt(T_m). That crossing exists since the same cylinder gives m≫T_m/log T_m when m≤T_m, and is immediate if m>T_m. Thus log(2D_(i+1))≤3log(2D_i)+log(C_x(2+n)), and iteration yields log T_m≪_x 3^n log(2+n)≪_x4^n. The earlier prime-intensity-tilt.md proves a stronger rank estimate; this weaker one suffices. At least n−1 marked primes are odd, so 2^max(0,n−2) divides the reduced numerator c_m because m is squarefree. Its available power of two is therefore ≫_x sqrt(log T_m).

Order the distinct eligible fractions by their denominators d. For large d there cannot be two at the same denominator because all are in (x,x+C₀/d²]. For d≤d' from any two terms, both numerator powers are ≥c_x sqrt(log d), since T≥d²/C₀. Their determinant is nonzero by Euler-ratio injectivity and divisible by the smaller power; hence their distance is at least c_x sqrt(log d)/(d d'). The same-side distances above x give an upper bound C₀/d². Consequently d'/d≫_(x,C₀)sqrt(log d). On L≤log d<2L there are O_(x,C₀)(L/log L) terms. Each costs O_(x,k)(1/log(2m))≤O(1/L) by the cylinder individual bound. Finally d≤sqrt(C₀X), so summing O(1/log L) over dyadic L proves the asserted triple-logarithmic bound. Bounded denominators permit only finitely many eligible rational labels. No rate of ordinary differentiability was used.

For an irrational x, b_x(d_m) can be large, and condition (4) can then exclude very little. The generic intermediate offsets r⁻²≪v and earlier reduced denominators above the stated thresholds can carry signed excess. The argument does not decide the original derivative question.
