# Which residue classes have a sublogarithmic mean?

Consider M = 17160990 = 2·3·5·7·11·17·19·23. The full-period count in the archived phase ranking has 110 residues r where gcd(r−F_s,M)>1 for every s. All other 17160880 residue classes have a positive logarithmic leading coefficient in the representation mean. The argument below proves that even on each of the 110 exceptional classes, a positive proportion of inputs in every sufficiently large dyadic interval have at least c_r log log X **different prime summands**, with c_r>0. Their indexed mean is also O((log X)^β), where β=log(12)/log(23)<1. These estimates leave the minimum open.

## A separate Fibonacci cell for every exceptional residue

The attached finite check reads the exhaustive phase ranking. It enumerates the 720 Fibonacci index classes and checks each of the 110 residues. Every one has an index class s₀ for which exactly one prime factor p of M divides r−F_s₀. The first such witnesses consist of 55 cases with p=2, two with p=7 and 53 with p=19. For s≡s₀ mod 720 the same p is the sole obstruction. The numerical index in the certificate is a residue, so index classes 0 or 1 are realized by adding a positive multiple of 720.

## Rows that escape that prime and preserve every other residue

Fix one of the exceptional residues and its p. For t=p^k−1, C_t is a unit at p. At odd p, the identity binom(2p^k,p^k)=2(2p^k−1)C_t and Lucas's theorem give C_t≡−1 mod p. At p=2, C_t is odd. For any other odd prime q|M choose e with q^e≡1 mod p² and q^e sufficiently large. Impose k≡−2 modulo the multiplicative order of p mod q^e. The same residue −2 solves all these conditions simultaneously. The least residue of t mod q^e is
```
(p²−1)(q^e−1)/p² .
```
It is more than q^e/2 for sufficiently large e. Doubling t in base q therefore produces a carry, so q divides binom(2t,t). Since t+1=p^k is coprime to q, this gives q|C_t. If q=2 and p is odd, t is a positive even integer, hence C_t is even. Infinitely many k in one fixed arithmetic progression now give coprime r−F_s−C_t and M simultaneously for the entire s-cell. Up to T there are at least a positive constant times log T of these different Catalan indices.

## From modular units to many different actual primes

Take t≤(log X)/(8 log 4) from that family, so C_t≤X^(1/8). The number H of chosen rows is comparable to log log X. Choose the s≡s₀ mod 720 with X^(1/3)≤F_s≤X^(1/2). There are at least a positive constant times log X of them. Their successive Fibonacci gaps exceed X^(1/8) for all large X. Hence all selected F_s+C_t are distinct. Their offsets are O(X^(1/2)). The prime number theorem for the finitely many unit classes mod M gives at least c_M X/log X actual odd primes p' in the translated interval [X/2−F_s−C_t,X−F_s−C_t] with p'≡r−F_s−C_t mod M, uniformly in the selected pairs. Summing and normalizing gives a mean at least c H over [X/2,X] in the progression. For each n the counted witnesses have different prime summands.

By [Lee's second-moment estimate](https://arxiv.org/pdf/1011.0173#page=4), summing over H translates of the prime-plus-Fibonacci count gives normalized second moment O_M(H²), by Cauchy–Schwarz exactly as in README.md. The mean lower bound implies that a fixed positive proportion has at least (c/2)H distinct prime summands.

For the upper estimate, the exceptional r have δ(r)=0. Any active Catalan row must have some q|M with q∤C_t. The base-q digit bound in README.md gives O(T^β) possibilities in t≤T, including O(log T) for q=2. The maximum of the seven odd-prime exponents in M is β. Using the bounded-error mean formula at T=O(log X) proves the upper bound. As the estimates apply to different statistics and different powers, they do not supply an exact growth rate on these 110 classes.
