# Growing two-prime support at defect one: uniform thin boxes and a large-gcd sector

**Paper results, 2026-12-05, generation 4.** Let m be an actual positive solution of 4φ(m)=3m+1=N=2^T ℓ^b r^c, where ℓ,r are distinct odd primes and T,b,c positive. Put M=max(T,b,c), u=min(T,b,c), R=max(ℓ,r). The following two restrictions each give a convergent sum of 1/log²(2N), even when ℓ,r vary:

1. R u^(11/9) ≤ M^(1/3−ε), for any fixed ε>0.
2. R ≤ A M^β and gcd(T,b,c) ≥ M^δ, with fixed A≥1, β≥0 and 3δ>1+β.

The first assertion extends the previous fixed-support thin-sector result to polynomially growing support. The second covers all three comparable large exponents when they have sufficiently large common divisor. Neither settles the balanced small-gcd sector, general rank, other defects, or the original derivative question. All logs below are natural.

## At least one of the two odd primes is absolutely bounded

The equation gives gcd(m,φ(m))=1, so m is squarefree. Since φ(m)/m>3/4, neither 2 nor 3 divides m. Each p|m satisfies p−1|φ(m), hence p−1=2^a ℓ^e r^f with a≥1 and e,f≥0. The factors with e=f=0 have p=2^(2^j)+1, j≥1 (a non-power of two would give a composite). The infinite product of 1+2^(−2^j) for j≥1 equals 4/3, by the finite identity for the powers of 1/2 and passage to the limit. Since 2^32+1=641·6700417 is composite, the totient ratio of the product of these Fermat-type factors is at least F0=(3/4)(1+2^−32), regardless of future Fermat primes.

Set z=min(ℓ,r). The sum L of 1/p over all the remaining factors of m is bounded by the sum over all distinct triples a≥1,e,f≥0,e+f≥1:

    L ≤ sum 2^(-a) ℓ^(-e) r^(-f)
      = (1+1/(ℓ−1))(1+1/(r−1))−1
      ≤ 2/(z−1)+1/(z−1)^2.

This uses injectivity of the factor-to-triple map, not prime counts. The product loss inequality ∏(1−x_i)≥1−∑x_i for 0≤x_i≤1 follows by induction. If z>2^36, then z−1≥2^36, L<2^−34 and m≥z (z divides φ(m)). Consequently

    3/4 + 1/(4m) = φ(m)/m
        ≥ F0 (1−L)
        ≥ F0 (1−2^−34)
        > 3/4 + 1/(4·2^36)
        ≥ 3/4 + 1/(4m),

a contradiction. Thus z≤2^36. The positive rational difference in the strict inequality is 37580963837/295147905179352825856. No hypothesis that there are only five Fermat primes is used.

The associated Lean candidate checks the finite product inequality and numerical threshold from the displayed Fermat and geometric-loss hypotheses, not the complete classification of factors or the analytic count.

## Uniform constants in the previous shortest-relation argument

We reviewed the two paper notes in runs/20261205T0055Z-quotient-incidence. Their fixed-base count is sound as an incidence upper bound: the quotient condition t|c does not assume t>1, and the singleton C term is essential. Here we track all base dependence explicitly. Write Λ=1+log(2ℓr) and permit any of the three exponents to be the thin coordinate. For a fixed pair of bases satisfying R≤A J^D (fixed A,D), count solutions with J≤M<2J and thin coordinate at most C, where 1≤C≤J^(6/13). For all large J uniformly in these bases,

    #solutions ≪ Λ³ J^(5/3) C^(11/9) log²(2J).          (U)

The implicit constant can be chosen independently of the bases; the threshold for sufficiently large J may depend on A,D. Proof:

**Prefix mass.** As in the previous small-prefix estimate, D0=∏_{p|m, log p≤Y} p satisfies 1/(4D0)≤1/(4m)+(log m/log 2)e^(−Y). Here log m is between c0 J and O(JΛ) for large J, with absolute c0>0. Let Y=J^(2/3) C^(−4/9), so C≤Y, Y≥J^(6/13), Y≤J^(2/3). Hence log D0≥Y−O(log(JΛ)) uniformly. Omitting 2,ℓ,r costs at most Λ. Under the polynomial-base hypothesis both errors are O_{A,D}(log J)=o(Y); retained mass is ≥Y/3.

**Shells and small orders.** For dyadic K≤log p<2K with K≤Y, the allowed predecessors p−1 have logarithmic candidate mass W(K)≪K^4 when K≤C and W(K)≪C K³ when K>C. All constants are absolute since all bases are ≥2 and the thin valuation of p−1 is at most C, even if it is the 2-adic one. Let H=|<2,ℓ,r>| mod p. It divides p−1 and is smooth on these three bases. For h≤H0, the primes of order H=h divide 2^h−1, so the total log mass is at most h log 2. Summing the geometric progression in the power of 2 after fixing the other two exponents gives ∑_{h≤H0, smooth}h≪H0 log²(2H0), with an absolute constant. This remains valid when 2 is the thin coordinate. Distinct congruent exponent triples have sup separation at least K/(2Λ): otherwise clearing negative exponents gives equal integers <p, violating unique factorization. Thus the full box packing is O(Λ³ (J/K)²(1+C/K)). With H0=K^(7/2) for K≤C and H0=C K^(5/2) otherwise, the small-order weighted incidence bound is O(Λ³ C J² K^(1/2) log²(2J)) in either case.

**Large orders.** Let the two broad bases generate a subgroup of order H2, and t=H/H2. The third exponent must be a positive multiple of t, so there are at most C/t such fibres. The broad lattice has index H2; write λ_p for its shortest nonzero sup norm. A fibre of full affine dimension has O(J²/H2) points, by the triangulation/index argument in the previous note. Collinear fibres have O(1+J/λ_p) points; singletons have at most one. These packing and volume constants are absolute. Consequently all fibres contribute O(CJ²/H+C+CJ/λ_p). To sum the last term, for any L≥1 the total log of distinct primes with λ_p<2L is O(Λ L³) by taking the product of the nonzero cleared differences for O(L²) vectors, each of logarithm O(Λ L). For any set of primes of mass W this yields

    sum log p/λ_p ≪ Λ^(1/3) W^(2/3),

by a dyadic split at (W/Λ)^(1/3) if W≥Λ; if W<Λ use sum≤W. No equidistribution is assumed.

Thus for large orders the volume term is O(CJ² K^(1/2)), and the deficient-rank and singleton terms are O(Λ^(1/3) CJ K^(8/3)+C K⁴) when K≤C, O(Λ^(1/3) C^(5/3) J K²+C²K³) otherwise. Sum through K≤Y. Because C≤Y, the low-shell bounds are absorbed by the high-shell bounds (also when the latter range is empty, simply use the same upper expressions). Since C^(1/3)Y/J≤1, the singleton total C²Y³ is absorbed. Divide the combined incidence estimate by Y/3:

    # ≪ Λ³ C J² Y^(−1/2) log²(2J) + Λ^(1/3) C^(5/3) JY
      ≪ Λ³ J^(5/3) C^(11/9) log²(2J).

The proof applies to all three choices of the thin coordinate and counts genuine solutions by overcounting congruences. It is not an extrapolation to C≈J.

## Sum over the growing supports

At least one odd base is ≤2^36; therefore there are O(R0) unordered pairs with max base≤R0, with an absolute (large) constant. In a dyadic block J≤M<2J under R u^(11/9)≤M^(1/3−ε), group R and u in dyadic intervals with upper endpoints R0,C. There are O(log²(2J)) groups. Nonempty groups satisfy R0 C^(11/9)≪_ε J^(1/3−ε) and hence C≤J^(6/13) eventually; R0 is polynomial in J. By (U) and Λ=O(log(2J)), their count is

    O(R0 J^(5/3) C^(11/9) log⁵(2J))
        = O_ε(J^(2−ε) log⁵(2J)).

The at most three choices of thin coordinate cost a fixed factor. Thus the whole block is O_ε(J^(2−ε) log⁷(2J)). Each term has weight O(J^−2), so the dyadic sum converges. Equivalently, a simple sufficient pair of cutoffs is R≤A M^β and u≤A M^α with β+(11/9)α<1/3.

## Large gcd: a complementary three-large-exponent sector

Let g=gcd(T,b,c). Then N=V^g for V=2^(T/g)ℓ^(b/g)r^(c/g). The already kernel-checked exponent-radical lemma (runs/20261204T2218Z-power-divisors) says every prime dividing g divides V; in particular g is {2,ℓ,r}-smooth. For G≤g≤2J, the number of exponent triples all divisible by g in the block is O((J/g)^3). For each dyadic interval [Z,2Z) there are O(log²(2Z)) smooth g, uniformly: fix the exponents of ℓ,r, then there is at most one power of 2 in this half-open interval after rescaling. Therefore

    ∑_{g≥G, smooth} g^−3 ≪ G^−3 log²(2G),
    # for fixed support and gcd≥G ≪ J³ G^−3 log²(2G).

Under R≤A M^β, there are O_A(J^β) possible pairs, by the absolute small-base bound. Taking G=J^δ gives total weighted block O_A(J^(1+β−3δ) log²(2J)), summable when 3δ>1+β. This counts actual triples with all three comparable just as well as imbalanced triples. In particular fixed support permits every δ>1/3. The smoothness restriction is important: summing over all integers g would only give G^−2.

## Refutation and scope

* The base bound does not rely on truncating the Fermat primes at F4: the missing composite F5 supplies a fixed gap even if every later candidate is prime.
* Non-Fermat triples include e=0 or f=0, so neither odd-prime family is accidentally omitted. The geometric reciprocal budget is an upper bound for all distinct factors.
* The uniform proof keeps the log-base loss in the small-order packing and in the short-relation product; dropping these constants for growing bases would be unjustified.
* The large-order bound includes singleton fibres with λ_p>J. H is smooth even when the broad bases exclude 2, because H divides p−1; the small-order bound still uses 2^h−1.
* The prefix deletion is valid for polynomially growing bases since their logarithms are o(Y); it is not valid as written for arbitrary enormous bases.
* Large-gcd summability relies only on the already checked prime-divisibility lemma. It does not assert that g is even or that every perfect power has a chain parent. There is no bound here for the small-gcd balanced sector.
* Exact rational arithmetic and the monomial balance were independently recomputed with Python fractions; the strict gap and exponents (5/3,11/9) agree. These are analytic/paper arguments, not a proof of the registered derivative theorem. A separate guarded Lean request verifies only the stated finite numerical obstruction. External independent review of the new paper estimate is still needed.
