# Exact cyclic matching threshold for every odd modulus

2026-12-09 UTC. Written proof with finite exact integer certificate, not a Lean or official stock verdict. This closes the odd-modulus near-saturation threshold without any asymptotic exception or intervening range gap. It supersedes the eventual odd-modulus conclusion of QuotientFourierCyclicMatching.md. It does not resolve the growing-length modular child or the unrestricted prize root.

**Theorem.** For every odd integer M>=3, with p the least prime dividing M, the least common length guaranteeing an SDR for every family of distinct nonzero directions and independently positioned cyclic APs in Z/M is exactly

    K(M) = (M+M/p)/2.

Use the definitions and proven exclusion inequality (6) in QuotientFourierCyclicMatching.md. Write ell=(M-M/p)/2=c(M), u=phi(M), w=omega(M), h=|B| for the number of holes of a Hall subfamily. As before, an eligible unit direction allows normalization B subset [0,ell-1]; if no such direction exists, saturated-order compression proves Hall. The cases h<=1 are automatic.

## 1. A single-prime quotient suffices for large hole sets

Take q=M/p. Then ceil(ell/q)=(p-1)/2. If p divides M exactly once, u/phi(q)=p-1 and epsilon_q=0. If p^a exactly divides M with a>=2, u/phi(q)=p and epsilon_q=p^(-a). Hence in both cases

    a_q = (u/phi(q))(1-epsilon_q)/ceil(ell/q) >= 2.

The quotient/Fourier exclusion inequality therefore gives at least 2h-C M/h excluded directions, where C=4 if p=3 and C=24 otherwise. In particular for h>=sqrt(C M) this is at least h. The same choice q=M/p gives a_q>=2 for any odd prime divisor p of an even M at its central cutoff: ell<= (M-M/p)/2 and the denominator is at most (p-1)/2. No exact classification of all even moduli is claimed here.

## 2. Uniform small-hole estimate

For any pair of distinct holes of difference order t>1 dividing M, put b=floor((ell*t-1)/M) and N_t(b)=#{1<=j<=b:gcd(j,t)=1}. Exactly u J/phi(t) units are excluded, where J=phi(t)-2N_t(b). All t are odd; the central cutoff guarantees J>=2, since there is at least one central unit and its negative is a distinct central unit.

Mobius inversion gives N_t(b)<=b phi(t)/t+2^(omega(t)-1): positive Mobius summands contribute nonpositive rounding errors and there are exactly 2^(omega(t)-1) negative summands, each with error at most one. Thus

    J >= phi(t)/p - 2^w,
    J/phi(t) >= max(2/phi(t), 1/p - 2^w/phi(t))
               >= 2/[p(2^w+2)].

The last inequality splits at phi(t)=p(2^w+2). The i-th distinct odd prime factor is >=2i+1; consequently

    u/M >= prod_(i=1..w) 2i/(2i+1) >= 1/sqrt(2w+1).

The squared product telescopes from (2i)^2 >= (2i-1)(2i+1). Hence the worst pair exclusion E_min satisfies

    E_min^2 >= 4 M^2/[p^2 (2^w+2)^2 (2w+1)].

Combining with section 1 proves Hall for every M satisfying

    M >= T(w,p) := C p^2 (2^w+2)^2 (2w+1)/4.

Indeed then E_min>=sqrt(C M), and a hole set with h<sqrt(C M) already has at least h-1 exclusions from any pair.

## 3. Analytic tail and complete finite reduction

The earlier divisor-stratum result in DivisorStrataCyclicMatching.md proves Hall whenever 2u>=M-1. Otherwise u/M<1/2, and the union-bound inequality prod_(r|M prime)(1-1/r)>=1-w/p forces p<2w. Also w>=3, since for at most two odd prime factors u/M>=8/15.

For w>=10 we have T(w,p)<=T0(w):=24w^2(2^w+2)^2(2w+1). The product of the first ten odd primes is 100280245065>53054870400=T0(10). For w>=10, T0(w+1)/T0(w)<(11/10)^2*4*(23/21)<6, while the product of the first w odd primes increases by a factor at least 2w+3. Induction proves M>T0(w) for every w>=10.

It remains to examine only 3<=w<=9 and odd prime p<2w. For a fixed pair, take the w consecutive primes starting at p. Their product is a lower bound on M, and the product of their (1-1/r) is a lower bound on u/M; multiplicities do not alter the latter. The 28 possible pairs are evaluated exactly in check_all_odd_central.py. Eighteen satisfy the totient criterion and five satisfy the analytic threshold from section 2. The remaining possibilities are precisely

    w   p    strict upper cap on M
    3   3    6300
    4   3    26244
    5   3    114444
    6   3    509652
    7   5    38025000

In the last row the least possible M is 37182145 (5*7*11*13*17*19*23). Increasing any exponent multiplies it by at least 5; changing the prime set multiplies it by at least 29/23. Both exceed the cap, so this row has just one candidate.

For the first four rows the exact sieve in the checker computes smallest prime, number of distinct prime factors and totient for all integers through 509652, and retains all odd moduli satisfying the respective strict caps and 2u<M-1. There are 29,247,117,9 candidates respectively. Including the last row gives 403. The sieve quantities are cross-checked against independent factorization for all 402 interval candidates.

## 4. Finite certificates and the sole exceptional check

For each of the 403 candidates, use the exact pair minimum and rational quotient criterion (section 4 of QuotientFourierCyclicMatching.md, implemented in check_projection_fourier.py). It certifies 402 candidates; the only remaining M is 105. This is an integer-arithmetic certificate, not an exhaustive search of all subsets for each modulus.

For 105, ell=35. For each delta in 1,...,34 compute the mask of units d such that min(delta*d^(-1) mod 105,-delta*d^(-1) mod 105)>=35. Independently construct the same masks by forward multiplication. Any normalized hole set B containing 0 has the union of these masks over positive differences as a lower bound for excluded units. Traverse subsets recursively by increasing elements; at each node verify popcount(mask)>=|B|-1, and prune if this count is already at least the largest possible extension cardinality minus one. Count each pruned subtree exactly by a power of two. The checker visits 788 nodes, prunes 758, and covers exactly 2^34 normalized subsets. This proves Hall for 105 independently of the earlier archived central-mask check. No candidates remain unresolved.

The exact all-odd checker imports check_projection_fourier.py. Two native Python runs produce byte-identical all-odd-central-receipt.json. Neither the analytic proof nor the finite certificates have a Lean kernel verdict.

## 5. Sharpness

Delete the two sites 0 and M/p. For length k=K(M)-1, the complement of a unit row has ell+1 sites, and the difference of the two holes, after any unit scaling, has least absolute representative at most (M/p)(p-1)/2=ell. Thus every unit direction can choose a row avoiding both holes. Every proper-order direction has at least p>=3 distinct cosets of its cyclic subgroup, one of which avoids both holes entirely. Choose such rows for all M-1 nonzero directions, with support in M-2 sites. Hall fails. Together with sections 1-4 this proves the exact formula for every odd M>=3.

The result is about the full direction universe near saturation. It does not imply a subpolynomial or polynomially improved growing-length expansion bound for arbitrary directions, nor an improvement of the written n^(4/3)/(log(2n))^(1/3) unrestricted bound. No upstream filing or official novelty/acceptance claim is made.
