# Successor-factor sieve and even valuation for level-18 seed rows

Research handoff by sess-20261208-1009-7079b0. This strengthens the [prime-specific CRT recurrence](../suffix-prime-crt/README.md), not the registered root. Assume its actual unitary-perfect hypotheses: 53 is the unique repeated odd prime, a=v2(n)=2 mod 4, m=262144 or 786432, e/m odd, F=(53^m+1)/2=product(q_i). Use the same established seed lower bound P, marked zero row, residual c_i>=1029, and positive-exponent cap s_i<=m/3, with q_i+1=2*c_i*53^s_i and s_i the exact valuation.

## Parity and recursive forbidden-prime sieve

The binary component already supplies 5 and the ordinary 5 component supplies 3. No further ordinary component may supply either. Each prime factor p of c_i is ordinary (53 removed, c_i odd), is different from 3 and 5, and itself divides n. As 5+1 supplies 3, p+1 is not divisible by 3. Thus p=1 mod 3, c_i=1 mod 3. The same holds for every seed q_i (all >5); 2*c_i*53^s_i=q_i+1=2 mod 3 therefore forces s_i even. This removes the earlier extra even-valuation assumption under these actual unitary hypotheses, in agreement with the earlier successor-parity argument.

For primes up to 5000 recursively mark p>5, p!=53, if p+1 is divisible by 3 or 5, a smaller marked prime, or the square of any odd prime other than 53. Such p cannot occur in n, by induction: each smaller marked prime is absent, while 3 and 5 have already been supplied and each ordinary odd prime occurs only once. The square exclusion uses the unitary product identity. 3 and 5 themselves are forbidden as *children of any seed*, not as members of n; 53 is separately excluded from c_i by exact valuation. Every c_i is squarefree and contains none of the forbidden primes. The c_i are pairwise coprime, since a shared ordinary child would have multiplicity two. In particular, since c_i>1, they are distinct.

Let w_j be the increasing list of integers c>=1029, c=1 mod 12 passing this finite sieve (including the small square tests). The sieve is only necessary, not a characterization. Let B_r=product_{j=1..r}(2*w_j-1), B_0=1. Every r distinct actual rows have coefficient product >=B_r, since q_i>= (2*c_i-1)*53^s_i. The first relaxed value w_1 is 1453. The sieve enumerates actual primes by trial division and applies only the proved implications.

## Sieve the two CRT coefficients

For b positive even, C=3*2^19, M=3*2^21, the preceding CRT argument shows c_i=53^(-b) mod C for a row with s_i=b. Let c(b) be the first representative >=w_1 which passes the finite successor sieve and whose candidate 2*c(b)*53^b-1 is nonzero modulo each prime <=5000 other than 2,3,53. This is a necessary condition because all seeds are prime and >5000.

For a suffix of r positive rows of minimum b and valuation sum V, let A be the complementary product (including the marked zero row). Put eps=(-1)^r. Then 2A=H*53^b+eps and H=(2+3*2^20-eps)*53^(-b) mod M, as in the previous CRT proof. All prime factors of A exceed 5000. Let h be the least positive representative of that class passing the conditions h*53^b+eps nonzero modulo each of the same small primes. Thus H>=h. Retain this coefficient, the minimum row coefficient 2*c(b)-1, and the distinct-row product B_(r-1) for the rest. Independently retain the trivial H>=1 bound and B_r. In the previous notation, the coefficient X in 53^m+1 >= X*53^(b+V-1) is at least

    max((53*h-1)*(2*c(b)-1)*B_(r-1), 52*B_r).

Define L by 53^(L+1)<=X<53^(L+2); then b+V+L<=m as before. Use the lower loss from 52*B_r to start the search. If D=m-S<=D0 and there are t positive rows, the marked zero row implies 2P*B_t<=53^D0+1. Each individual positive row satisfies 2*c(b)-1 <= floor((53^D0+1)/(2P*B_(t-1))). All these inequalities remain valid if the actual c exceeds the minimal relaxed representative.

## Replay and conclusion

The same greedy upper recurrence as the previous packet starts with U=D0 and iterates r=t down to 1. Choose the largest positive even b<=m/3 satisfying b+L<=U and the coefficient cap, and add b to U. Dropping sortedness and all other compatibility between choices enlarges the feasible set. Monotonicity of feasible b in U proves inductively that this bounds the actual partial valuation sum plus D. If no b exists, the chosen t is impossible. When final U<m for every t, D<=D0 is impossible.

The exact replay excludes D<=44 for m=262144 and D<=48 for m=786432 with the kernel-checked progression premise P=34359738370. Since D is even, this proves D>=46 and D>=50 respectively. The stronger, separately computational, P=786432000000002 gives the same bounds in this relaxation. The next thresholds fail to be excluded by this algorithm; those are not counterexamples. The outside 53-adic contributions O=e-S are therefore at least e-m+46 and e-m+50 respectively under the stated premises.

Replay: python -I verify.py. The stdout, exit code and hashes are archived. No new Lean kernel or axiom audit was performed; this is a mathematical proof with exact numerical replay, not a registered proof, and no claim about a uniform outside upper bound is made.
