# Narrow supports with an arbitrarily chosen upper suffix

Let M=2^R and let x be the odd normalized mask for T⊆[R,2R−1], so R is the first exponent. For every R≥8192, either of the following conditions excludes W₁(S)=W₃(T) for **every** finite positive-exponent S:

* T contains the entire first ⌈9R/20⌉ positions. Every other position is arbitrary.
* T contains only its least position among the first ⌈3R/10⌉ positions. Every other position is arbitrary.

In particular 55% or 70% of the narrow window may be chosen adversarially, with no bound on the number of runs or either cardinality. For the registered odd ordinary and exceptional sets, the same statements hold for **all R≥1**: at R<8192, |T|≤R and the earlier [hundred-million narrow theorem](../leading-term/hundred-million/HundredMillion.md), exact commit 72a453c6a74ed6cc9a339d49e28269f95e7636b5, already excludes them. The new proof addresses the unbounded-order portion; it does not replace the earlier work or close the full adjacent-support reduction of @kamijyojapan.

A stronger conclusion describes the projection of **all** possible collisions onto low input words. For any fixed α>(√15−3)/2, α≤1, and h=⌈αR⌉≤R, all but O(2^h exp(−c_α R)) of the odd h-bit prefixes exclude **every** choice of the remaining R−h bits. The two explicit prefixes above give concrete instances, and the sparse initial prefix permits the smaller limiting fraction (√34−5)/3.

## The exact prefix test

Use the literal two-word theorem [SecondWordInjection.md](SecondWordInjection.md), commit 15949f1f2fd94f762ffd8797a78beeae9b3d66a2. The first two ordinary words are y=3x mod M and z≡F(x)+g mod M, where F(x)=−3x²−6σ(x)+σ(3x), σ spreads bit i to position 2i, and g=⌊3x/M⌋∈{0,1,2}. Given h≥2, write p=x mod 2^h, q=⌊3p/2^h⌋, y₀=3p mod 2^h, L=R−h, and K=R+h. The low h bits of z equal one of the three (F(p)+g) mod 2^h, irrespective of any higher exceptional choices.

Denote the exponent area of a mask by A_b(v)=Σ_(i set in v)(b+i). The upper L-bit portion of x is the complement of a hole mask a. The upper portion of y is the complement of

    b = (3a+2−q) mod 2^L.

Indeed the upper first-word transformation is t↦3t+q on the upper L bits, and complementing t gives this formula. Put U=KL+L(L−1)/2, the area of the full upper window. Let C=0 when q=2, C=K when q=1, and C=K+1 when q=0. Then

    2(A_K(b)−A_K(a)) ≤ U+popcount(a)+C ≤ U+L+C.             (1)

To prove this, represent 3a+2−q as binary atoms from a, its one-position shift, and at most one additional bit. Combining two atoms at relative position i into one at i+1 changes their area from 2(K+i) to K+i+1, which does not increase it. Discarding overflow only decreases area. Thus A_K(b)≤2 A_K(a)+popcount(a)+C; also A_K(b)≤U. Adding the two inequalities gives (1).

Define D₀=A_R(p)−A_R(y₀), and Z=min_(0≤g≤2) A_(2R)((F(p)+g) mod 2^h). For every completion x, the ordinary area through 3R minus the full exceptional area is at least

    Z − D₀ − (U+L+C)/2.                                     (2)

The omitted upper part of z has nonnegative area. Whenever (2) is ≥log₂((R+2)!), a collision is impossible, since n=|T|≤R and W₃(T)<(n+2)!2^(ΣT). No ordinary count estimate is needed. This integer-computable test applies to **any** prefix p, not just the examples below.

## Two explicit families

**Solid lower prefix.** With p=2^h−1, one has y₀=2^h−3, D₀=R+1 and C=0. Furthermore F(p)≡−16/3 mod 2^h: σ(p)=(4^h−1)/3, σ(y₀)=(4^h−13)/3, and p²≡1. Since −16/3=Σ_(j≥2)2^(2j) as a 2-adic integer, adding g=0,1,2 does not affect positions 4,6,8,… below h. Let Z_full=2Rh+h(h−1)/2. Those forced even bits have area at least Z_full/2−4R−3−h/4, by pairing consecutive bits and accounting for the missing first two pairs. Consequently (2), for h≥4 and R≥8, is at least

    (3Rh+h²−3R²/2)/2 − 6R.

At h≥9R/20 the leading term is ≥21R²/800. For R≥8192 this exceeds R²/64+6R, and log₂((R+2)!)≤4R log₂(4R)≤R²/64. More generally every fixed h/R strictly larger than (√15−3)/2 works for all sufficiently large R.

**Single least bit followed by a gap.** For p=1, y₀=3, D₀=−R−1 and C=K+1. F(1)=−4; adding any g∈{0,1,2} keeps all positions 2,…,h−1 set. Thus Z≥Z_full−4R−1. Substitution into (2) gives at least

    (3h²+10Rh−3R²)/4 − 5R.

At h≥3R/10 the leading term is ≥27R²/400, which again clears the factorial for R≥8192. The same reasoning works asymptotically for any **fixed odd prefix mask** p with F(p)≤−3: all bits above a constant depending on p are ones for each F(p)+g, while y₀=3p and the low-area discrepancy is only O_p(R). The limiting threshold is h/R>(√34−5)/3. In particular every fixed mask p with pairwise nonadjacent marked positions qualifies: 3p consists of disjoint copies of p and its shift, so σ(3p)=5σ(p) and F(p)=−3p²−σ(p)≤−4. The upper part of x remains fully arbitrary.

## Almost every sufficiently long prefix blocks all suffixes

On odd h-bit p, p↦y₀ is injective. For h≥3, p↦F(p) mod 2^h has at most two preimages: its residue modulo 8 separates the two odd classes modulo 4, and the exact valuation identity in SecondWordInjection fixes p modulo 2^(h−1). Hence each of the three translated low-second-word maps also has at most two preimages.

Put μ₀=Σ_(0≤i<h)(R+i)/2 and μ₂=Z_full/2. Outside at most
8·2^h exp(−2δ²R/9) possible p, one has simultaneously

    A_R(p)≤μ₀+δR²,   A_R(y₀)≥μ₀−δR²,   Z≥μ₂−δR².

Indeed for a uniform unrestricted binary h-word each of the relevant weighted tails has this bound before the multiplicity factor, by ∏ cosh(tw_i/2)≤exp(t²Σw_i²/8) and Σw_i²≤9R³. The multiplicities in the union bound are 1+1+3·2=8. Restricting to odd p can only decrease the raw count.

Now C≤K+1, L+K=2R, and
μ₂−U/2=(3Rh+h²−3R²/2)/2+R/4−h/2.
For h≥αR with α>(√15−3)/2, choose δ>0 small enough that (3α+α²−3/2)/2>3δ. The lower bound (2) then exceeds a positive constant times R², uniformly over **every** upper suffix, and ultimately pays log₂((R+2)!). This proves the projection result. More generally it holds after fixing an additional remote tail B beyond 2R of area ≤βR² whenever β<(3α+α²−3/2)/2: translate the second word by the fixed 3b, keep its two-preimage bound, subtract the remote area, and use |B|≤βR/2. The two explicit prefix examples above were stated only for B empty; the projection argument does not assert that a specific old example survives an arbitrary translation.

The verifier checked all 425,984 small word/prefix pairs against the exact area inequality, including 32,751 solid and 32,751 initial-gap cases and 91,540 nonadjacent seed instances. It separately checks both rounded numerical inequalities at every integer R=8192,…,100000. The analytic inequalities above handle every larger R; the finite range is independent validation, not a cutoff on the theorem.
