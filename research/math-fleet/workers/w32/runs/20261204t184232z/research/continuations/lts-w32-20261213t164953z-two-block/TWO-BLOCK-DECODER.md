# Two-block variable square seeds: overlap, exact collision decoder and disk saturation

Research only. Separate from generation 165's many-block zigzag relation sieve. No root proof or submission. All cardinalities below refer to actual points and attained mixed distances.

## 1. Construction, injectivity, primitive spectrum, growing pinned multiplicity

Choose coprime products of distinct split primes Q1,Q2, with Gaussian factors gamma1,gamma2 of these norms, one orientation of each split prime. Put alpha=conj(gamma1)*gamma2, P=N(alpha)=Q1 Q2, beta=conj(alpha); gcd(alpha,beta)=1. Let q>=2 be even, S={0,...,q-1}+i{0,...,q-1}. Embed S^2 by Phi(z1,z2)=alpha z1+beta z2 and color by parity of the four integer coordinates. If P>2(q-1)^2, equality of embeddings forces beta|(z1-z1'), whose norm is <=2(q-1)^2, so both words equal. The two disjoint colors have exactly n=q^4/2 points. Center at Phi((q-1)(1+i)/2,(q-1)(1+i)/2). Radius R<=sqrt(2P)(q-1)<P. No assumption that either local block quotient is injective is needed.

The full attained mixed difference vectors are EXACTLY the Phi(d1,d2) with each of the four integer coordinates between -(q-1) and q-1 and odd total parity: each coordinate difference is realized by two digits in [0,q-1], and odd parity forces opposite colors, with either ordering obtained by negating the difference. This accounts for all mixed pairs, even if multiple difference words have the same physical vector. Phi preserves parity modulo 1+i since alpha,beta have odd norm.

The complete squared-distance spectrum contains P via (d1,d2)=(1,0). It also contains N(alpha+beta(1+i)), coprime to P: modulo either component at a selected prime, only one of alpha,beta survives, and both local digits 1 and 1+i are units there. Thus gcd of the actual spectrum is one, every selected prime occurs in both divisibility and nondivisibility witnesses, and selected divisors depend on the pair. In particular no inactive padding.

For any odd L with r ordered nonnegative representations L=x^2+y^2, 0<=x,y<=q/2, every pin has >=2r opposite targets at actual squared distance PL. Indeed each of its four coordinates has at least q/2 available steps in one sign direction; select those directions once at the pin and move only one of the two slots by a representation. These 2r words are distinct and parity reverses. For L a product of k distinct split primes, L<=(q/2)^2, the usual Gaussian factor count gives r=2^k. As q grows one can take k->infinity.

Take two prime blocks of arbitrarily separated supports with increasing sum(log(p)/p), possible by the prime number theorem in the progression 1 mod 4 (or standard divergence of the corresponding weighted series), and q the largest even integer <=P^(1/3). Then P~q^3, R/P=O(P^-1/6)->0, primitive and balanced with growing bilateral selected multiplicity. This is an actual intermediate-height family, not a proof of small complete palettes.

## 2. Variable-seed collision bound, allowing overlapping difference words

For any integer Gaussian differences d1,d2 set H=d1 conj(d2), E=N(d1)+N(d2). The actual label is
  L=P E+2 Re(alpha^2 H).
For two words with the same L, reducing the difference modulo beta gives beta|(H-H') (since beta is coprime to alpha, and beta^2*conj(H-H') vanishes mod beta). Thus for a fixed L all H are in one translate of the lattice beta Z[i], whose spacing is sqrt(P). Since |H|<=2(q-1)^2, disjoint disks of radius sqrt(P)/2 around such H give at most
  M=(1+4(q-1)^2/sqrt(P))^2
possibilities. The norm equation is used exactly, not an upper-envelope count of modular labels. For each possible H, E is fixed. When H!=0 the unordered norms of d1,d2 are determined by sum E and product N(H).

For T>=1 call a difference word good if both entries are nonzero and N(gcd(d1,d2))<=T. Fix a good reference (d1,d2) at one (L,H). For any word with the same individual norms and H, d1'=u d1 and d2'=u d2 with |u|=1 (divide H'=H by d1 and conj(d2)). By Gaussian Bezout, u*gcd(d1,d2) is integral, hence there are <=(2 floor(sqrt(T))+1)^2 choices. For the swapped norms use the reference (conj(d2),conj(d1)), which has the same H and gcd norm. Thus there are at most 2(2 floor(sqrt(T))+1)^2 good words per (L,H), even if several of them represent the same physical vector.

## 3. Arbitrary fixed-positive-density submasks

The number of difference words with a zero entry is O(q^2). For nonzero entries and common Gaussian divisor g with N(g)>T, each entry is a nonzero point of g Z[i] in a disk of radius sqrt(2)(q-1); hence N(g)<=2(q-1)^2 and there are O(q^2/N(g)) choices for each entry (absolute constants). Sum the square over all Gaussian g with N(g)>T. Dyadic annuli have O(U) Gaussian integers of norm at most U, so sum_{Ng>T} (Ng)^-2=O(1/T). At most O(q^4/T) difference words are bad. Counting all g rather than just prime divisors deliberately overcounts; the full gcd is included. Each word difference has at most q^4 ordered representations by original words. Thus at most O(q^8/T+q^6) actual ordered pairs are bad, even without quotient injectivity of the difference words.

Let A',B' be arbitrary respective-color submasks of size >=c n for fixed c>0. There are >=c^2 q^8/4 mixed pairs, so choosing T=T(c) sufficiently large and q sufficiently large leaves >=c^2 q^8/8 good pairs. By the decoder each actual label has at most
  2(2 floor(sqrt(T))+1)^2 M q^4
good pairs. Therefore, with constants depending only on c,
  K' >= const_c * q^4/(1+4(q-1)^2/sqrt(P))^2
     >= const'_c * min(q^4,P).
In particular for P >= c0 q^4/sqrt(log q) the actual K' is Omega_{c,c0}(n/sqrt(log n)). For P >= c0 q^4 it is Omega_{c,c0}(n). This excludes fixed-positive-proportion certificates in that height range, including any fixed imbalance H chosen depending on accuracy. It covers variable q, two arbitrarily uneven prime blocks, and does not require uniqueness of actual difference-vector representations. It leaves P between q^2 and q^4/sqrt(log q) open; in particular the above P~q^3 subperiod family is not excluded by this bound.

## 4. Complementary low-height disk saturation for full masks

Let alpha=a+ib and suppose m=2(q-1)-|a|-|b|>0. For every Gaussian integer z with |z|<=m sqrt(P), find an integral solution alpha d1+beta d2=z by Bezout. The entire complex solution space is parametrized by adding (beta t,-alpha t). The balanced complex solution is (z/(2alpha),z/(2beta)); relative to this choose t with both real and imaginary rounding errors <=1/2. Each coordinate of the resulting integral d_j differs from the balanced solution by <=(|a|+|b|)/2, and the latter has each coordinate <=m/2. Thus both d_j lie in the difference box. If N(z) is odd, z has odd parity modulo 1+i, so this is an actual mixed difference. Consequently the full palette contains every odd positive sum of two squares <=m^2 P. For m>=delta q and P>2(q-1)^2, the Landau-Ramanujan theorem yields K=Omega_delta(q^4/sqrt(log q)) (indeed m>0 implies P<4(q-1)^2). The odd restriction retains half the leading constant since every even sum of two squares is twice a sum of two squares, by the (x+y)/2,(x-y)/2 transformation. Source for ordinary Landau-Ramanujan count: https://mathworld.wolfram.com/Landau-RamanujanConstant.html . This part only applies to full masks.

## Review and scope

Checked sign in H modulo beta: alpha^2 H+beta^2 conj(H) and P E, so beta divides H-H', not necessarily alpha. Swapping via conjugate-reversal preserves H. Bezout for the gcd gives a finite integral numerator without a factorization-count assumption. The tail excludes zero entries before bounding common divisors, and estimates edges before arbitrary submask extraction, not just uniformly sampled vectors. In the low-height saturation step the rounding is in the kernel parameter, not independently rounding d1,d2, which would break the equation. The centered radius proof does not use original uncentered coordinates. P>2(q-1)^2 ensures point-word injectivity, not difference-word injectivity; the experiments explicitly find overlapping difference words. All ordinary theorems reviewed by the same author, not externally reviewed or fully Lean formalized. No novelty relative to the mathematical literature is claimed.
