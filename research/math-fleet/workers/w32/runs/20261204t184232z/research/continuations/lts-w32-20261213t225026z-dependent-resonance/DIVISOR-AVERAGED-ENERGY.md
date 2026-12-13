# Divisor-averaged spectral energy for variable Gaussian square alphabets

Research only. Exact target Erdos661.erdos_661. Generation 169 acquired by fast-forward CAS bb57b0ddf52a74f86db319d723e206775cbd4c43 after generation 168's lease expired. Starting worker head 3b1f2d84fd75403179efff1b80981b1424f69114. No competing legacy lease or publication intent for this exact target. This theorem removes the primitive-word/unit-digit density hypothesis in the preceding exact polynomial decoder energy method. It is not a root proof.

## 1. The actual family

Choose distinct nonreal Gaussian slopes lambda_j, no two conjugate, j=1,...,b, b>=2. Set g_j(T)=1+lambda_j T, G(T)=product g_j(T), w_j=G/g_j, P=N(G), with integer T. For side q_j>=2 let C_j={0,...,q_j-1}+i{0,...,q_j-1}; W=product C_j, U=product q_j^2. Physical image of a word is sum_j w_j d_j.

Take M divisible by every rational prime dividing 2, N(lambda_j), and any nonzero norm N(lambda_j-lambda_k), N(lambda_j-conj(lambda_k)), including j=k in the last case. If T=0 mod M, no bad prime divides any g_j norm, since g_j=1 mod that prime. If a good rational prime divided two norms, choose a prime of Z[i] above it and in its residue field choose a vanishing orientation for each g. Subtracting gives T times a nonzero slope difference, a contradiction; T cannot vanish in that field because g=1+lambda T. The same argument at a single slot with conjugate slope rules out a common Gaussian factor of g_j and conj(g_j), including inert factors. Thus the rational norms Q_j are pairwise coprime and supported only on split primes. At any selected split prime outside M, choose one prime over p and enforce T=-lambda_j^{-1} in its F_p residue field for its private slot j; the rational CRT permits arbitrarily large T in these simultaneous classes. The selected primes can lie in widely separated finite blocks with growing total sum(log p/p), by divergence for split primes. Extra split factors need not be controlled.

For large T, reduction modulo g_j gives injectivity on all finite difference words because a nonzero local difference of two words has modulus <=2 sqrt(2)(q_j-1)<|g_j|. In particular point words embed injectively. The origin radius divided by sqrt(P) tends to zero since sum |d_j/g_j| tends to zero. Color by parity of the sum of real and imaginary integer digits. If U is odd, remove the zero word from the larger color. The colors are balanced of size floor(U/2). Every odd-parity difference word is attained: one chooses its two endpoint digits in the square intervals coordinatewise; when all q_j are odd the only singleton representations have every coordinate extreme and even total parity, so removal of zero cannot remove all representatives. Unit edges in every slot give attained labels P/Q_j, whose gcd is one. Thus every selected prime has both divisibility and nondivisibility witnesses among actual mixed distances. This is a positive primitive, subperiod balanced family, not a small-palette theorem.

## 2. Exact norm polynomial decoder

For general distinct nonreal poles of affine Gaussian linear polynomials g_j, put S_j(X)=product_{k!=j}g_k(X), F_d=sum_j d_j S_j. Its degree <=b-1. Evaluation at the distinct root of g_j recovers d_j up to a fixed nonzero factor, so d -> F_d is injective over Q(i), including for arbitrary alphabets. Norm polynomial F_d bar(F_d) (coefficient conjugation) has integer coefficients and degree <=2b-2. For fixed finite alphabets, take integer T larger than 1+2C^2, where C bounds the sum of absolute coordinate norms of coefficients of every F_d. The elementary integer-polynomial root bound makes actual scalar equality equivalent to norm polynomial equality. This is a high-evaluation theorem; low-height data below are not assumed to obey it.

Fix a nonzero norm polynomial. Real roots have forced multiplicities in a factor; for each nonreal conjugate pair with total factor degree m, there are m+1 allocations, <=2^m. Thus there are at most 2^(b-1) monic shapes, equivalently projective complex lines of possible difference words. The old primitive-unit estimate bounded only words having a unit or primitive content. Here all integral Gaussian words on each line are considered. Let p be a primitive Gaussian vector on such a line, obtained by dividing any integral representative by its Gaussian gcd. Bezout gives that any other integral word on the line is c p with c in Z[i]. On a fixed norm label N(c) is fixed, because F_cp=c F_p. Hence the number of words on the line is at most r_2(N(c)), exactly the number of Gaussian scalars of that norm. No uniform bound on this representation count is imposed.

## 3. Divisor-averaged energy, uniform in all side lengths

Let m_j(z)=(q_j-|Re z|)(q_j-|Im z|) for z in the local difference square, zero outside. The number of ambient ordered pairs of word difference d is m(d)=product m_j(d_j). Its local additive energy is E_j=sum_z m_j(z)^2=((2q_j^3+q_j)/3)^2; E=product E_j. Write E_j*=E_j-q_j^4 for nonzero differences. For q_j>=2, E_j*=(4q_j^6-5q_j^4+q_j^2)/9 >=q_j^6/4.

For a nonzero Gaussian e, put h=N(e). If any nonzero local difference is divisible by e, its quotient lies in a disk of radius R=sqrt(2)(q_j-1)/sqrt(h)>=1. The disk is inside a square with at most (2R+1)^2<=9R^2<=18q_j^2/h lattice points. Each squared pair weight is <=q_j^4. Therefore
    sum_{z!=0, e|z} m_j(z)^2 / E_j* <= min(1,72/h).
This bound is uniform in the variable side length.

For a nonzero word d with support size at least two let c(d) be its Gaussian gcd up to a unit. Gaussian unique factorization gives r_2(N(c)) <=4 tau_G(c), where tau_G counts Gaussian divisors up to units. Indeed a split rational p with valuations a,b contributes a+b+1 <=(a+1)(b+1) to r_2/4, inert primes have forced exponent in a norm representation, and the ramified prime has one forced factor. This includes unit content.

Fix a support S of size >=2, and choose any two active coordinates. Under the product probability with local weights m_j(z)^2/E_j* on nonzero coordinates, the probability that e divides every active coordinate is at most (72/N(e))^2, by independence of those two coordinates; all other probabilities are <=1. Sum over all e up to units. The max-coordinate shell k contains 8k Gaussian integers of norm >=k^2, and quotienting by the four units gives
    sum_{e up to units} 1/N(e)^2 <=2 sum_{k>=1} 1/k^3 <3
by the integral bound on the decreasing series. Consequently
    sum_{d with support >=2} m(d)^2 r_2(N(c(d))) <= 4*72^2*3 E < 2^16 E.
The fixed-support product weights sum to product E_j* on active slots times q_j^4 on inactive slots; summing over supports is <=E. This proves the uniform content average with no small-content or primitive-edge exceptional set. No hypothesis relating q_max to b.

## 4. Actual mixed-distance theorem

Let A,B be arbitrary disjoint coupled masks of sizes a,c inside W, and let M_2 count actual ordered mixed pairs whose word difference has support at least two. Put S0=sum_j(q_j^2-1). At any pin at most S0 targets differ in only one slot; thus M_2>=ac-min(a,c)S0, so M_2>=ac/2 when max(a,c)>=2S0.

Let r(d) count actual ordered mixed pairs in the masks of difference d and support>=2. It is <=m(d). For each attained distance L, split its words into at most 2^(b-1) monic shapes as in section 2. Cauchy-Schwarz first over shapes and then over the actual words on each shape gives
    sum_L (sum_{d: label(d)=L} r(d))^2
    <= 2^(b-1) sum_{d: support>=2} r(d)^2 r_2(N(c(d)))
    <= 2^(b+15) E.
Each sum is over attained words, not arbitrary allocation patterns. The included pairs need not be all mixed pairs, and their palette is contained in the full palette. Cauchy again gives
    K >= M_2^2/(2^(b+15) E).
In particular if max(a,c)>=2 S0,
    K >= a^2 c^2/(2^(b+17) E).
For balanced n=delta U and all q_j>=3,
    K/n >= delta^3 / 2^17 * product_j q_j^6/(2 E_j)
         >= delta^3 / 2^17 * (729/722)^b.
Thus at exact polynomial decoding heights this excludes every fixed positive ambient density and even exponentially vanishing balanced densities delta>=exp(-alpha b) for alpha<log(729/722)/3, as b grows. The threshold max(a,c)>=2S0 is automatic there, since S0/U<=b/9^(b-1). Side lengths may grow without any bound, and content sizes may be large. At q_j>=4 the factor is >=128/121. This is a height-independent obstruction within the exact decoder regime, not for arbitrary evaluations. When b is fixed and positive-density masks have enough two-slot edges, it also gives K>=constant*n independently of side length. It does not give a uniform epsilon/H obstruction for arbitrary imbalance or arbitrarily vanishing ambient density, and does not establish the balanced root.

## 5. Genuine scalar exception below the decoder threshold

Take lambda=(1+i,1+2i,1+3i), T=4, q_j=3. Q=(41,89,169), P=616681; w=(-71+100i,-23+80i,-7+60i). The balanced sets each have 364 points and R^2=542408<P. Actual complete palette 1855; polynomial fingerprints yield 1928 classes, so 73 class mergers, a 3.79% saving relative to the formal palette, not a saving over a compact grid. The exact common-pin example uses B pin (-7,60), A targets (-462,44),(-462,76). Both actual squared distances are 207281. The associated difference words d=(-2,-2,0,0,1,-2) and e=(-2,-1,0,-2,1,-1) (real/imag coordinates interleaved) have real part 25T^2+14T-1, imaginary parts respectively 5T^2-15T-4 and 3T^2-15T-4. Their norm polynomial difference factors exactly as
    4 T^2 (T-4)(4T+1).
In fact (5T^2-15T-4)^2-(3T^2-15T-4)^2=2T^2(8T^2-30T-8)=4T^2(T-4)(4T+1).
Thus the equality is attained at T=4, not a persistent polynomial identity. It survives the odd-color balancing deletion. This is a concrete low-height scalar collision at a common pin, not a promise of asymptotic compression. More general dependent slopes or simultaneous evaluation varieties remain open.

## 6. Review boundaries

Reviewed the Bezout primitive direction argument, scalar norm representation bound, nonzero weighted sublattice count, shell sum up to units, support conditioning, and all constants separately. The proof never assumes that the actual norm determines its support; the projective-shape cap is on the full polynomial, and the divisor average is stratified only afterwards. This avoids the subtle false assumption that a nonreal pole root of the norm polynomial must be a zero of F_d rather than bar(F_d). The 70 exact finite configurations and both implementations are a separate low-height test, not a proof of the asymptotic bound. Same-worker mathematical review, not independent external referee. Ordinary analytic proof; new Lean files only elementary interfaces and exact finite witness. No official root checker or submission.
