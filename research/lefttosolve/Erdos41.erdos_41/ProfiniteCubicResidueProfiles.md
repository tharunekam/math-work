# Prime-square cubic residue laws and profinite critical-density obstruction

Written mathematical result, not a kernel-verified proof of the root. Unlike CubicPolynomialMultiplicity.md (which uses exact integer polynomial sums, and excludes the pure-cube case from its prime-modulus argument), the obstruction below works solely with joint residue *laws*. The coefficients can vary arbitrarily between primes and even between finite collections of primes. The ordinary integer sizes of the sequence need bear no relation to any polynomial. Prime squares give a uniform gain even for a cubic which is a permutation modulo the prime.

## Sharp uniform local lemma

Let p>3 be prime, p=2 mod 3, q=p², and let f∈(Z/qZ)[X] have degree at most 3. Write T_q(s)=#{(x,y,z)∈(Z/qZ)^3: f(x)+f(y)+f(z)=s}. If f mod p is a nonconstant linear polynomial then T_q(s)=q² for all s. In every other case,

    max_s T_q(s)/q² >= 1 + 1/p - 1/p².                         (1)

The lower bound is sharp. In particular any cubic with leading coefficient a unit modulo p has the gain, irrespective of its discriminant or its p-adic lifts.

For a linear reduction, each residue has a unique preimage mod p; each of these lifts uniquely to a preimage of any prescribed lift of its value because f' is a unit. Thus f is a permutation mod p².

If the reduction is constant, all sums lie in one residue modulo p, so some of the p lifted residues has at least q³/p triples, yielding gain p. If the reduction is quadratic, after invertible translations and scalings reduce modulo p to x². For a nonzero t, the number of solutions of x²+y²=t is p−χ(−1) and for t=0 it is p+(p−1)χ(−1), where χ is the Legendre symbol. Indeed the norm in the quadratic field or the split product in F_p×F_p gives these counts. Summing over z gives p²+pχ(−s) solutions of x²+y²+z²=s, so a suitable s has p²+p. Any triple of roots modulo p has p³ lifts to triples modulo p²; averaging over the p lifts of s preserves or increases the normalized maximum. Hence the gain in this case is at least 1+1/p.

For a cubic reduction with unit leading coefficient, depress the cubic modulo p²: translations of the input, multiplication of the output by a unit, and a common output shift do not change max T_q. We may use g(x)=x³+ux. If u≠0 mod p, the reduction is not a permutation: the nonzero norm equation x²+xy+y²=−u has p+1 solutions, since X²+X+1 is irreducible over F_p. At most two lie on x=y, and every other one gives g(x)=g(y). The ternary convolution of a nonuniform probability law on F_p cannot be uniform: its nontrivial Fourier coefficients are cubes of the input Fourier coefficients. Thus T_p(s) is nonconstant.

Every T_p(s) is divisible by p. To see this, sum the indicator 1−(g(x)+g(y)+g(z)−s)^(p−1) over F_p³ and reduce modulo p. A monomial can survive only if all three exponents are positive multiples of p−1. Its total degree is at most 3(p−1), so the only possible surviving exponent vector is (p−1,p−1,p−1), which would have to come entirely from (x³+y³+z³)^(p−1). It cannot occur when 3 does not divide p−1. The mean of T_p is p², so its nonconstant values imply max T_p≥p²+p. The same lifting average yields max T_q≥p⁴+p³.

It remains to treat u=0 mod p, when reduction of g is a permutation but g mod p² is not. The equation x³+y³+z³=0 mod p has p² solutions; exactly one is the all-zero triple. Every other triple has at least one unit partial derivative (p>3), so has exactly p² lifts for each specified lift of the target. The all-zero triple has p³ lifts, all giving zero modulo p² because u is divisible by p. Consequently

    T_q(0)=p²(p²−1)+p³=p⁴+p³−p².

For every nonzero target mod p all p² base triples are nonsingular, hence each lifted target has p⁴ solutions. For a nonzero target divisible by p, only the p²−1 nonsingular triples contribute. Therefore this last formula is exactly the maximum, proving sharpness of (1) for every depressed cubic with u=0 mod p.

## Joint CRT laws, no independence assumed of the actual row

Let A be a finite integer B3 set in [0,N], m=|A|>0. For a finite set P of primes p>3 with p=2 mod 3, let Q=∏_(p∈P)p². Let π be the probability distribution of a uniformly chosen member of A modulo Q. For each p choose *any* polynomial f_p of degree ≤3 modulo p² whose reduction is not nonconstant linear. Let ν_p be the distribution of f_p(U_p) for a uniform residue U_p modulo p², and let ν=⊗ν_p under the CRT.

Suppose π dominates δν pointwise, 0≤δ≤1 (this permits an arbitrary dependent contaminating distribution of mass 1−δ). Positive convolution gives π^{*3}≥δ³ν^{*3}. The product law has a target residue attaining the product of its individual maxima. Each integer sum from A has at most six ordered representations, so any residue modulo Q has at most 6(floor(3N/Q)+1) such representations. Hence

    δ³ ∏_(p∈P)(1+1/p−1/p²)
        ≤ 6Q(floor(3N/Q)+1)/m³
        ≤ (18N+6Q)/m³.                                    (2)

This is an exact finite inequality. It holds when f_p, δ, P and the row vary with N; it requires no bound on the coefficient heights.

For an infinite B3 set having positive upper cubic density c, take arbitrarily large cutoffs with m≥cN^(1/3). If on those cutoffs the law of a fixed finite collection of prime-square coordinates asymptotically dominates δν (entrywise error tending to zero), pass to the limit in the finite-dimensional probability simplex. Then (2) gives

    δ³ ∏_(p∈P)(1+1/p−1/p²) ≤ 18/c³.

Consequently if P can be arbitrarily large with divergent sum of 1/p, the dominated product mass δ must tend to zero. In particular if P consists of the eligible primes through Y then δ=O_c((log Y)^(−1/6)), by the usual Mertens estimate in progression 2 mod 3; divergence alone suffices for the qualitative contradiction. No independence assumption on π itself is made. The same argument works for a different product law selected for every finite P.

One convenient conditional formulation: order the coordinates p₁,…,p_k. If for each preceding coordinate vector of positive probability the conditional law of the next coordinate dominates (1−ε_p)ν_p, then π≥∏(1−ε_p)ν by induction (zero-mass prefix vectors cause no issue when the product measure vanishes there). For ε_p<1, the finite bound becomes

    Σ_(p∈P) [log(1+1/p−1/p²)+3 log(1−ε_p)]
        ≤ log((18N+6Q)/m³).

Thus even a dependent system of residue laws with summable uniform conditional contamination, or with ε_p≤(1/3−η)/p eventually for any fixed η>0, cannot persist at critical density across a family with divergent reciprocal sum.

## Application to highly irregular integer sequences

Let a_n enumerate an infinite ordinary B3 set in increasing order. Suppose a_n≤D n³, and for each eligible prime p there is a (possibly unrelated) polynomial f_p mod p² as above for which a_n≡f_p(n) mod p² outside a zero-density set of indices (the exceptional set may depend on p). For any finite P, the union of exceptions is zero-density. Uniform sampling of n through m gives independent uniform n residues modulo all p² in the limit. The empirical joint law of a_n modulo Q therefore tends to ν, with δ=1. The cubic deadline gives m≥c N^(1/3) through all sufficiently large physical cutoffs, so (2) contradicts divergence of the prime reciprocals. Even replacing the deadline by positive upper cubic density suffices because the empirical convergence holds through every index cutoff. This includes profinite cubic laws with arbitrarily irregular actual magnitudes, unlike a real-polynomial approximation assumption.

This does not say that arbitrary integer B3 sets have such congruence profiles, or that total-variation approximation on a growing CRT product forces pointwise domination. The unrestricted root is not solved; the new obstruction is a prime-square arithmetic restriction on possible joint profiles.

## Audit

Independent exact integer cyclic convolution verifies 41,408 residue counts at primes through 101; all 1,805 depressed cubic laws modulo p² for p=5,11,17,23,29 (85 pure-reduction laws and 1,720 nonpure lift checks); 140 additional lower-degree laws; and all 3,025 target residues of a two-prime-square CRT product. No finite minimax search was rerun.

Inspected current worker STATE, the 38 intervening commits since 4cb4b64470bd4abe0d8853a25c53285a4b9ee444, current quotient-ray, marked-recurrence, rank-loss graft and polynomial multiplicity results, and the official brief generated 2026-12-06T05:21Z (open, zero active agents). The large comparison from db23882 was capped, so branch-wide novelty is not certified beyond the inspected sources. Reconciled all four original depth-15 receipts: 1,420,726,015 + 1,520,066,998 + 952,479,364 + 1,508,493,540 visits plus 33,608,892 opening visits = 5,435,374,809, contiguous 38,690 seeds and matching source/binary pins. All jobs in 47496292885 and 47499924933 and witness 47510630714 succeeded; only the positive witness has a checked kernel receipt, not the exhaustive global lower bound. No claim of kernel verification for the new theorem. No upstream root submission.
