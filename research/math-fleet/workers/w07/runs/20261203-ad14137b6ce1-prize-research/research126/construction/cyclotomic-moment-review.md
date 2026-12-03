# Independent review of the cyclotomic moment obstruction

| Review record | Value |
| --- | --- |
| Reviewer ID | `/root/erdos126_construction` |
| UTC timestamp | 2026-12-03 18:15:39 UTC |
| Reviewed source | `research126/new-route/cyclotomic-moment-bound.md` |
| Reviewed SHA-256 | `14dc4dbc1dcd9a0b48e061aee50ce83485e74fbe5f31462b8d177876bf8c8e5e` |

Reviewed the full final source `research126/new-route/cyclotomic-moment-bound.md`, SHA-256 `14dc4dbc1dcd9a0b48e061aee50ce83485e74fbe5f31462b8d177876bf8c8e5e`, independently read and hashed on 2026-12-03. The final note's normalized ordinary Taylor-coefficient proof also passes. For Φ_(p^a)(1+u)/p, every coefficient below degree φ(p^a) is integral because the numerator is congruent to u^φ mod p. Each denominator p thus consumes ≥p−1 degrees, yielding exactly the stated valid common denominator L_r. For non-prime-power m>1 one has Φ_m(1)=1, so these normalized factors introduce no denominators. The binomial height bound is a convex average over the monomials of F_i, and log L_r is bounded via (r+1)!. Thus the Taylor proof and the independent Euler-cumulant proof below establish the same arithmetic consequence. The tests in the fixed-moment fiber section below were additionally audited on 2026-12-03 by the new-route researcher, including simultaneous ordinary-value and degree distinctness.

The stated divisibility, common-anchor upgrade and small-support consequence are correct. This applies to the positive, distinct ordinary multinomial values a_i of a fully compatible symbolic clique. It imposes no moment condition on arbitrary numerically smooth pairs. The scalar-one and conductor restrictions in the proposed graph ensure the required numerical support bound. Rational edge-dependent scalars preserve the logarithmic derivative calculation, but their primes must be counted separately when applying the numerical bound.

## Moments and divisibility

Write δ=T d/dT and substitute T=exp(s), so δ becomes d/ds. Use the Bernoulli convention B₂=1/6. Near zero,

    log((exp(js)−1)/(js))
       = js/2 + Σ_{l≥1} B_{2l} (js)^(2l) / ((2l)(2l)!).

For m>1, the cyclotomic factorization by Möbius inversion cancels all log s terms. The normalized even logarithmic derivative (2l/B_{2l})δ^(2l)log Φ_m at 1 is ∑_{d∣m} μ(m/d)d^(2l)=J_{2l}(m), a positive integer. In particular 12δ²log Φ_m(1)=J₂(m). Constants and monomials have zero log derivatives of order at least two.

The centered Laurent representative of a multinomial with partition λ of d≤D is F_λ(T)=T^(−h)M_λ(T²), h=(d²−Σ_{a∈λ}a²)/2. It is unchanged by T↦1/T, hence all its odd log derivatives at 1 vanish. The polynomial representative in the graph is multiplied by T^K for one common K, changing only the first derivative to K. Its mass a=F_λ(1)=d!/∏a! is the same. Let S_{2l}(u)=Σ_{j≤u}(j^(2l)−1). On either representative the l-th normalized even derivative is exactly

    B_l(λ)=2^(2l)[S_{2l}(d)−Σ_{a∈λ} S_{2l}(a)].

It is an integer between zero and 2^(2l)D^(2l+1): S_{2l} is superadditive since its summands are nonnegative and increasing. For l=1 this gives the proposed 4[S₂(d)−ΣS₂(a)].

If all vertices have equal earlier even derivatives through 2l−2, then their lower-order log derivatives through 2l−1 agree, including the common first derivative and zero higher odd derivatives. Subtract their common log Taylor polynomial through order 2l−1 (excluding the possibly unequal constant log masses), exponentiate, and add the two power series. The resulting normalized derivative of log(F_i+F_j) at order 2l is exactly

    (a_i B_l(i)+a_j B_l(j))/(a_i+a_j).

Full cyclotomic factorization with monomial and nonzero scalar makes this rational number an integer by the Jordan totient calculation. Consequently, writing g=gcd(a_i,a_j), the integer (a_i+a_j)/g divides B_l(i)−B_l(j): subtract B_l(j) and use gcd(a_i/g,(a_i+a_j)/g)=1. Common gcd reduction or a common integral scale of the masses does not change this primitive ratio.

If M=max_{i,j}|B_l(i)−B_l(j)|>0, every pair of unequal labels has primitive sum at most M. For two equal labels pick any common anchor b of another label. Write a_i/b=u_i/v_i, a_j/b=u_j/v_j in lowest positive terms. Then u_i+v_i,u_j+v_j≤M. The primitive sum of the pair is at most

    u_i v_j+u_j v_i ≤ (u_i+v_i)(u_j+v_j) ≤ M².

This includes every pair and improves the valid looser constant 2M². At l=1 it gives H≤16D⁶, where H is the largest primitive numerical sum.

## Consequence of the numerical support bound

The height result in NONLINEAR.md gives n≪k(log H+log(2n)) for all sufficiently large n with k supporting numerical primes. For k≤π(CD) and D≥2, the bound H≤M² above gives

    n ≪_C D(l + log(2n)/log(2D)).

Indeed log M≤2l log 2+(2l+1)log D. With x=n/D≥1, the residual log ratio is O(1+sqrt(x)), and hence x≪_C l+1. (For x≤1 the conclusion is immediate.) No separate polynomial upper bound on n is needed here. In particular unequal second derivatives force n=O_C(D); unequal first varying fixed even derivatives force n=O_{C,l}(D). If n/D tends to infinity, every fixed finite list of the normalized even derivatives must therefore agree exactly over each entire clique eventually. It is important that the order is fixed while taking this asymptotic.

## Uniform control of the first unequal order

For two partitions λ,µ having distinct numerical values define the signed multiplicity function on positive sizes

    η(a)=(1_{a=d_λ}− multiplicity of a in λ)
            −(1_{a=d_µ}− multiplicity of a in µ).

The support size t is at most 2√(2D)+2, since k distinct positive parts cost at least k(k+1)/2. Also Σ aη(a)=0. The polynomial P_{2j}(a)=Σ_{v=1}^a v^(2j) satisfies P_{2j}(−a−1)=−P_{2j}(a), by its finite-difference equation and its value zero at a=0 and a=−1. Thus, with x=2a+1,

    P_{2j}(a)=x(x²−1)R_{j−1}(x²),

where R_{j−1} has degree exactly j−1. The first t of these R polynomials span all polynomials of degree below t. Equality of the normalized even derivatives up through order 2t would force

    Σ_a η(a)x(x²−1) q(x²)=0   for every deg q<t.

The subtracted linear term in S_{2j}=P_{2j}−a cancels because Σaη=0. Vandermonde interpolation at the t distinct squares now gives η=0. This implies equal ordinary multinomial masses since their ratio can be written ∏_a (a!)^η(a), a contradiction. Therefore some derivative differs by l≤2√(2D)+2, giving an independent n≪_C D^(3/2) bound even without distinct h or scalar-one edges whenever k≤π(CD).

The sharper test-polynomial argument developed by the new-route researcher also passes review. Let L=max supp η, y_a=(2a+1)², and w_a=η(a)(2a+1)((2a+1)²−1). The sum of absolute w_a is O(D³), since Σ a|η(a)|≤4D and a≤D. The integer |w_L| is at least 1. Equal even moments through l impose annihilation of all tests of degree <l. A Chebyshev polynomial on [0,y_{L−1}], normalized to one at y_L, suppresses the lower nodes by a factor exceeding 2Σ|w_a| in degree O(sqrt(L)log(2D)); its evaluation argument at y_L exceeds 1 by Θ(1/L). A second test vanishes at every node L/2<a<L using normalized factors (y−y_a)/(y_L−y_a). There are O(D/L) nodes and each of these factors has absolute value at most O(L²) for y≤y_{floor(L/2)}. Multiplication by (y/y_L)^m leaves the top value one and suppresses the lower nodes geometrically for m=O((1+D/L)log(2D)), with a sufficiently large absolute constant. This gives

    first differing l ≪ min(sqrt(L),1+D/L)log(2D)
                      ≪ D^(1/3)log(2D).

For explicit constants, Σ|w_a|≤108D³ since |w_a|≤27D²a|η(a)|. On rescaling [0,y_{L−1}] to [−1,1], the top argument is 1+16L/(2L−1)²≥1+4/L, whose arcosh is ≥1/sqrt(L) by cosh(x)≤1+x² for 0≤x≤1. The degree m₁=ceil(sqrt(L)log(432D³)) then makes the reciprocal top Chebyshev value at most 1/(216D³). For the other test let u≤8D/L count killed nodes. Below L/2 each normalized killing factor has magnitude ≤9L² (denominator is a nonzero integer), and y/y_L≤4/9. Taking m₂=ceil((log(216D³)+u log(9L²))/log(9/4)) gives the same bound for all un-killed lower nodes, in degree u+m₂. Both test polynomials have top value one, so their inner product with w is nonzero by |w_L|≥1. A test of degree d witnesses inequality of one of the first d+1 normalized moments. The L=1 case also follows immediately from the sole nonzero atom.

Applying the numerical estimate above proves n≪_C D^(4/3)log(2D). A separate O_C(D) result for all such cliques or a superlinear construction is still missing.

## What equality of finitely many moments allows

For each fixed r≥1, there are, for every sufficiently large D, at least c_r D² partitions of one total d≤D whose first r normalized even derivatives all agree, whose h labels are pairwise distinct, and whose ordinary multinomial values are pairwise distinct. These are candidate vertices only. They are not asserted to have cyclotomic sums.

Choose finitely many distinct odd integers x≥3 and a nonzero signed integer vector η_x such that

    Ση_x=Ση_x x=Ση_x x³=⋯=Ση_x x^(2r+1)=0,
    Ση_x x² ≠ 0.

Such a choice exists because 1,x,x³,…,x^(2r+1),x² are linearly independent polynomials and the odd integers ≥3 are infinite: their full-rank evaluation on some finite rational grid follows by induction. Clear denominators in a nullvector of the first rows on a full-rank square evaluation matrix. Discard zero coordinates. Let X_max be the largest surviving node and X_second the next largest. Both positive and negative multiplicities occur, with the two multisets having equal count m and sum S.

For an odd scale L, replace node x by the positive part (Lx−1)/2 in each multiset. This gives two alternative partition blocks of the same total (LS−m)/2. For j≤r, S_{2j}((Lx−1)/2) is a linear combination of 1,x,x³,…,x^(2j+1), by the odd symmetry just proved. Thus the two blocks have equal sums of S_{2j}. Their sums of squared parts differ by (L²/4)Ση_x x², which is nonzero.

Use scales L_j=3^(j+j₀) for 0≤j<J, where j₀ is a sufficiently large constant depending only on the nodes. Take eight blocks at each scale, choosing e_j∈{0,…,8} blocks of the positive type and 8−e_j of the negative type. All 9^J resulting partitions have the same total d_J=8Σ_j(L_j S−m)/2 and the same first r even derivatives. Their h labels differ because the change in the squared-parts statistic is proportional to Σ_j e_j 9^j, which uniquely encodes the digit vector.

Their numerical values also differ. Fix a constant c strictly between max(X_second/2,X_max/4,X_max/6) and X_max/2. For j₀ large, at each scale the prime number theorem supplies a prime p_j between cL_j and (X_max L_j−1)/2. This prime exceeds every smaller part at that scale and all parts at the preceding smaller scales. It occurs exactly once in the factorial of the maximal part because that part is <2p_j. In two distinct digit vectors take their largest differing scale j. Larger-scale factorials and the common numerator d_J! cancel. The remaining denominator valuation difference at p_j is (e_j−e'_j)η_{X_max}≠0. This proves numerical distinctness.

Finally d_J grows on the order of 3^J with constants depending only on r and the fixed choice of nodes. Taking the largest J with d_J≤D gives 9^J≫_r D². Thus exact agreement of any prescribed fixed moments, numerical distinctness and distinct degrees still allow quadratically many vertices. The pairwise edge condition, or the behavior at a growing moment order or other root of unity, would have to provide an additional restriction.

## Remaining checks on the identity specialization proposal

For m>1, Φ_m(1) is p for prime powers m=p^e and one otherwise, by the divisor product for (T^m−1)/(T−1). Distinct primitive residual factors need only be counted once in Q; every prime from their values at one divides Q(1), and |Q(1)|≥(u+1)! when u different primes divide this nonzero integer. This gives the claimed O(b/log(2+b)) with b=log|Q(1)|, including b=0. If b=o(n), splitting at sqrt(n) gives o(n/log n). The exact centered one-row sum identity follows upon multiplying by T²−1 and factoring (T^(i+j)−1)(T^(i−j)+1). For dyadic interpolation choose an integer power of two in [n/(2L),n/L] for each fixed L, take a subset of the available clique and apply π(CD)=O_C(D/log D), then send L→∞. These steps verify a sufficient conditional construction; none proves existence of the needed superlinear compatible cliques.
