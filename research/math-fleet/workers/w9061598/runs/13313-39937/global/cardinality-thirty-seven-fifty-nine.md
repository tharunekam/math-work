# Excluding the least odd support sizes in ranks five and six

This research packet is scoped to the registered 13313/39937 H1 at parent blob 4a63048e368422a9af0701e96280c39e579e769d. It builds on the forest/source work at 695f1dd731f53d2585b6c61b448ea1a17a5e9f17, the rank-five data at a76d806f2a4c416117bafc29d30febc37db8c043, and the independent C-successor enumeration and all-index valuations at 9cd7b8e13690457229bc76fa8ad5b7bb9ecc500c. Canonical parent credit belongs to @ApolloLaboratory and prior F8 structure to @Gdyan2022 #81811.

## Conditional conclusions

* In the entire rank-five case, at least 37 distinct primes divide n.
* In the exceptional 10321 rank-six case, at least 59 distinct primes divide n.

These are mathematical deductions with independently executed exact numerical subcalculations. They do not bound the binary exponent uniformly. Neither a kernel receipt for their complete registered telescope nor an upstream PR is claimed.

Write a=v₂(n). The assumptions force 3328|a and a>0, so a+1≥3329. In the unitary product identity, a+1 is the sum of v₂(p^e+1) over odd primes p. Each repeated exponent is even in the two cases at hand, contributing 1. For a simple prime q the summand is v₂(q+1). The older mod-three parity theorem on the worker shows that ω(n) is odd.

For a variable marked base t among F,P,X let s=v₂(e_t), M=(t^(2^s)+1)/2 and K=(t^(2^s)+3)/4. The earlier source argument gives two separate simple primes for every t. If M is composite these are two primary primes with valuation v₂(q+1)=1. If M is prime, then M supplies its own odd successor K and one prime q of K is selected outside the low pool. In a support count with no further primes, K=dq with all factors of d in the actual low simple set. K is squarefree, and d-cofactors of distinct donors are pairwise coprime. Therefore v₂(q+1)=v₂(K+d), since d is odd. The uniform estimates from 9cd7b8e are v₂(K+d)≤floor(log₂d)+22, +26, +23 for F,P,X respectively, for all d<2^4000. A second primary in a composite case costs only one unit and fits the same upper bound with d=1.

## Rank five

The 35-prime lower bound and the three 12-prime boundary prefixes are in a76d806f. Assume equality at 35. If there are 13 low simple primes in addition to the seven core, the 166-element pool disjointness allows nine other simple primes, leaving no spare prime. The actual product of the low simple primes is smaller than 2^(13·45+33), while their v₂(q+1) sum is at most 13·45+23. The five even repeated bases, five fixed primary simples and two variable primary simples give a contribution of 12. The other two variable slots contribute at most (13·45+33−1)+48. The resulting bound is below 3329. Thus only the three exact rows of twelve remain.

Each leaves one spare prime after counting the nine mandatory high simples. The separate C result at 9cd7b8e ensures that the spare is either a second direct simple prime in C, or a prime t of (s_C+1)/2 not among the possible low tips, where C=r^h s_C and s_C is the sole simple C-factor. The general argument in that packet separates this new simple from the other marked-source slots, and its exact census eliminates all three low-tip evasions. A direct C prime is 1 modulo 13312 and contributes 1. In the successor case, C<2^3044 and r>2^43, hence s_C<2^3001. Since t is odd and t≤(s_C+1)/2≤2^3000, one has t+1≤2^3000 and v₂(t+1)≤3000. This also accounts for the largest possible spare contribution in the direct case.

For the remaining F/P secondary slots, a low prime p appearing in a cofactor d must be an unsaturated simple tip and satisfy t^(2^s)≡−3 mod p. The odd part of ord_p(t) must equal the odd part of ord_p(−3), and v₂(ord_p(−3))≤max(0,v₂(ord_p(t))−s_min), where s_min is 3 for F and 9 for P. The exact order tests use a complete factorization of p−1 and repeated modular exponentiation. This allows some extra tips; the resulting bound remains an upper bound.

The union of eligible tips has respective product bit lengths 79, 103 and 135 on the three rows. Their core-plus-row binary valuation sums are 134, 122 and 126. Allowing five repeated contributions plus a conservative nine primary units plus (bits−1)+48 and the known low sum gives 274,286,322. Including the spare gives 3274,3286,3322. Every case contradicts a+1≥3329. Oddness gives ω(n)≥37.

## Rank six

The finite 2^45 walk in this case has 18 terminal rows with only 31 additional simple primes. A refined estimate now shows that each forces a 32nd simple below 2^50. For fixed odd m∈{r,F,P}, the singleton roots 2^v m−1 that are 1 modulo 3 have one parity of v. Successive possible values grow by a factor strictly larger than four. Thus their total reciprocal mass above T is at most 4/(3T), before multiplying by the existing geometric forest factor alpha. Take the smaller of this bound and the previous full harmonic bound for each singleton separately; subtract these linear singleton terms from the remaining mixed-product expansion. Known-mark products of degree 0 through 3 are enumerated internally up to 2^52. The companion program recomputes the 17,726-row baseline and the 18 boundary rows before this final continuation. The strictly positive cutoff gaps include 47−40, 62−43 and 94−43 in units of 10^-15.

There are 25 new candidate values made solely from known factors. A further first simple q below 2^50 whose q+1 involves r must equal 4r−1,16r−1,or 64r−1. Indeed r>2^43 implies that the remaining odd factor is below 64. It cannot have an odd prime factor: all the seven named core primes are already saturated and every other permissible odd n-prime is at least 2223. The power of 2 has even positive exponent by q≡1 and r≡2 modulo three, with exponent at most 6. Neither of the other large marks fits this size range.

The 123 known possible primes have 4189-bit product D. It is coprime to NA,NB,C. The terminal gcds against F,P,X are 15,105,15. All known high primary slots are 1 modulo 4 and hence differ from the three additional r-dependent values, each 3 modulo 4. To select a secondary prime outside both D and these three, observe that their product is below 2^150 whenever all are in range. If K has all prime factors in the enlarged set, its squarefreeness implies K/gcd(K,D)≤2^150. For F at indices 3 through 6, the respective quotient lengths are 400,798,1598,3205 bits; for all larger F indices and every admissible P/X index, K>D·2^150. This gives all eleven high simple primes outside the selected low set.

Assume ω(n)=57. Then the seven named simple primes, 31 further low simples below 2^45, a 32nd below 2^50, eleven high simples, six repeated bases and the binary prime exhaust the support. The actual low simple product is strictly less than 2^1478, using 33 bits for the core product. Its v₂(q+1) sum is at most 1468, using 23 from the core. The three secondary slots together contribute at most 1477+22+26+23=1548 by pairwise disjoint low cofactors. The six repeats and eight primary slots contribute 14. Thus a+1≤1468+14+1548=3030<3329. Together with the previously proved odd lower bound 57 this yields ω(n)≥59.

## Reproduction

Run node rank-five-order-caps.js, node rank-six-singleton-tail.js, and node rank-six-extended-pool.js. Their complete JSON outputs are the three companion receipts. FinalCardinalityArithmetic.lean isolates the last additions and contradictions only. It is a kernel candidate written during the executor outage and is distinct from a checked full registered statement.
