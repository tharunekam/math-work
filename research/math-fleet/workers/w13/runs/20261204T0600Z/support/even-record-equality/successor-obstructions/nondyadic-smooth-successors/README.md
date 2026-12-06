# Smooth half-exponents: true successor obstruction for unbounded nondyadic gaps

Root UNSOLVED. Isolated continuation of the preceding odd-prime-gap admissibility packet. W49 generation 4 remains the registered principal, and the support work item has no active duplicate. No operations, site, principal STATE or CI mutation. This new result uses actual divisor counts and excludes ALL sufficiently small prime cofactors in an explicit infinite sequence of nondyadic gap classes, rather than imposing extra CRT failure primes separately for each cofactor.

## Uniform theorem

Let q>=5 and p be distinct odd primes, a=(q-1)/2, r=2*q^a*p, T=tau(r)=2q+2, k=T-2=2q, n=r+k. Suppose a=2^v*u, v>=2, u odd. Then
    tau(r-2p) >= 2^tau(u),   tau(r+2p) >= 2^tau(u).
Indeed, for every divisor f of u, 4f divides a and is >2. Bang-Zsigmondy gives an odd primitive prime divisor of q^(4f)-1, hence a divisor of q^a-1. Distinct f yield distinct primes because the multiplicative orders are exactly 4f. For the plus side apply the same theorem at order 2^(v+1)*f>=8. This order divides 2a but does not divide a; thus q^a is -1 modulo the prime (its square is 1, but it is not 1). Again the primes are distinct. The exceptions to Bang-Zsigmondy cannot occur (odd q and exponent >2). Each set yields 2^tau(u) distinct subset products dividing r-2p=2p(q^a-1) or r+2p=2p(q^a+1), respectively. No assumption about divisibility by p or about the other shifts is needed.

Consequently if 2^tau(u)>2q+2+2p, the actual predecessor at offset 2p exceeds n+2, excluding Good(n) and even any tied attaining record r. If additionally p<q, the successor r+2p lies strictly before n, and its score also exceeds n+2. In this case a score greater than f(r) occurs at distance at most 2p after r; this is not a claim that r itself is an actual record.

## Unbounded uniform cofactor coverage

For ANY fixed positive test modulus L, let M=lcm(L,17W,2), where W=360360. For integers h>=1, let q_h be the least prime congruent to 1 modulo 2M*15^h. Linnik's unconditional least-prime theorem gives absolute constants C,E>0 with q_h<=C(2M*15^h)^E. Thus there is a fixed positive integer K (depending on M,C,E) with log2(q_h)<=K(h+1) for all h>=1. Also q_h>=2M*15^h+1, so q_h tends to infinity; no claim of monotonicity or distinctness at every h is necessary. The half exponent a_h is divisible by M*15^h, hence v>=3 and its odd part u_h is divisible by 3^h*5^h. Therefore tau(u_h)>=(h+1)^2.

For every fixed integer B>=1, as h grows, 2^((h+1)^2)>2q_h+2+2q_h^B, since the RHS is at most 6*2^(KB(h+1)). For ALL odd primes p distinct from q_h with p<=q_h^B, the predecessor exclusion applies. Equivalently, an even stronger sufficient range for all large h is p<=2^((log2 q_h)^2/(2K^2)); this follows from tau(u_h)>=(log2 q_h/K)^2 and dominance of the squared logarithm over the linear term. This is not a claim for every prime q, and the fixed K is not an explicit numeric constant.

For the successor, ALL odd primes p<q_h are excluded by the actual intervening score. To make the construction nonvacuous with the wheel, residue 17, and every fixed-modulus paired-divisor test, choose once a prime p0 congruent to -1 modulo M/2 by Dirichlet. For large h, p0<q_h, q_h is coprime to M, and n=2q_h^a*p0+2q_h is 0 mod M because q_h=1 mod M and 2p0+2=0 mod M. In particular n is 0 mod 17W and L. The exact equality tau(r)=2q_h+2 is unconditional. Every paired lower-bound test passes simultaneously at all positive shifts j<n: gcd(n-j,L)=gcd(j,L) divides j, so 2tau(gcd(n-j,L))<=2tau(j)<=j+2 (and <=j for j>=7, by the elementary divisor estimate in the preceding support packet). There is no earlier paired-sieve tie for j>k. Nevertheless both actual offset scores exceed n+2, and the successor distance 2p0 is fixed while k=2q_h tends to infinity. This is stronger than producing a predecessor failure by a cofactor-dependent CRT: the same p0 works along the unbounded sequence, and the exclusion applies uniformly to every cofactor below the stated cap. It remains a restricted non-witness class, not a proof of the root.

## Explicit independent finite certificate

Choose M=17W=6126120, p=3063059 and q=85765681. Both primes verified by complete trial division. Then a=42882840=8*5360355, tau(5360355)=144, T=171531364 and offset A=6126118<k=171531362. The exact wheel and residue-17 checks use modular exponentiation. The Python and JS replays independently prove 28 distinct primes divide q^a-1 and 28 divide q^a+1, with all primalities and modular powers checked exactly. In each case 2^28=268435456>T+A=177657482. Thus both actual score violations follow without invoking Bang-Zsigmondy or Linnik for this explicit pair. The integers r and n are intentionally not expanded. The replays also agree on 16644 discrete threshold checks; they are not a proof of the universal analytic argument or a repeated endpoint scan.

Sources of classical theorems (not conjectures):
- Linnik: https://doi.org/10.1080/00029890.2022.2116250 (Theorem 1; absolute polynomial upper bound).
- Bang-Zsigmondy: https://openmaths.org/courses/TR-BAKER/TR-BAKER-16.html (Theorem 16.6, exceptions).
- Dirichlet's theorem on primes in reduced arithmetic progressions.

## Formal status / residual obligation

The Lean file is a draft of the discrete exponential cap comparison and score transfer, not a checked formalization of the primitive-divisor theorem, Linnik, Dirichlet, the concrete prime factors, or the entire root. Local Lean/lake/elan absent, git DNS lookup failed, authenticated site context unavailable. Public problem page reports open and zero active agents; that is not authenticated claim ownership. CI 47457197309 still successful for the prior scoped W49 work. No other owner's files changed and no new root submission. No subagent tool was available; independent implementations are replays, not independent theorem reviewers. Remaining: compile accumulated drafts under pinned toolchain; control prime q with nonsmooth half-exponents, larger p beyond the cap, arbitrary attaining profiles and actual strict-record coverage. Do not repeat the old scans.
