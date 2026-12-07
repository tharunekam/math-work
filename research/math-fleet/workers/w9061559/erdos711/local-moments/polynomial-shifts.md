# Uniform matching for shifts satisfying a small polynomial congruence

Write L_n=lcm(1,…,n). For a shift m the H slots are m+1,…,m+H. A matching chooses one distinct slot divisible by each row d. For a set D of rows, write P=lcm(D) and τ_n(x)=#{d≤n : d divides x} for positive x.

## A finite obstruction for a specified shift

Suppose D⊆[1,n] is deficient in H slots: their neighborhood U in the interval has fewer than |D| positions. Write b=⌊H/n⌋. Fix an integer center c and use relative slots y, so that c+y ranges over the interval. Let F be a nonzero integer polynomial of degree r<b. Let E={d∈D : d divides F(−c)} and let M be the maximum of τ_n(|F(y)|) over slots with F(y)≠0. Then

    (b−r)|E| ≤ |U| M ≤ (|D|−1) M.

Every row has at least b hits. The polynomial has at most r integer zeros, so at least b−r hits of each retained row avoid the zero slots. At such a hit, c+y≡0 modulo d, whence F(y)≡F(−c)≡0 modulo d. Each remaining slot can therefore be incident to at most τ_n(|F(y)|) retained rows. Count these incidences on both sides.

In particular, if P divides F(−c), at least one nonzero slot value has τ_n(|F(y)|)≥b−r+1. This is a local test on the actual shift. It still applies when P is exponentially large.

There is also a test for an approximate congruence. For any nonconstant integer polynomial F of degree 1≤r<b, subtract the integer of smallest absolute value congruent to F(−c) modulo P. The resulting polynomial is nonzero and satisfies the exact congruence. With T(n,t) as defined below, this shows

    distance(F(−c), P·Z) + max_{slots y}|F(y)| ≥ T(n,b−r+1).

In particular every positive integer q satisfies distance(qc,P·Z)+q⌈H/2⌉≥T(n,b) when c is a middle slot and b≥2. This explicitly excludes rational approximations of small denominator to c/P.

A complementary bound records the whole period. When P divides F(−c), put U'={y : c+y∈U and F(y)≠0}. Then

    P^(b−r) divides ∏_{y∈U'} |F(y)|.

For each prime power p^e exactly dividing P, at least one row of D is divisible by p^e. At least b−r different hits of this row survive the removal of polynomial roots. Each contributes at least e to the p-adic valuation of the product. Combining these divisibilities over all primes proves the claim. Since |U'|≤|D|−1, the maximum nonzero |F(y)| is at least P^((b−r)/(|D|−1)). The approximate-congruence bound also holds with this expression in place of T(n,b−r+1). For instance, when log P≥δn for fixed δ>0 and |D|≤n, the corresponding lower bound is at least exp(δ(b−r)).

## Explicit shifts in the full matching problem

Suppose a nonzero polynomial G of degree r<b satisfies G(m)≡0 modulo L_n and every nonzero |G(−y)| for 1≤y≤H has τ_n(|G(−y)|)≤b−r. Apply the finite test with c=m and F(Y)=G(−Y). Then every D⊆[1,n] meets Hall's inequality, and the H-slot interval admits a matching of all rows.

For example, fix C>0. Let S be a nonempty set of distinct integers with |s|≤n^C, write h=|S|, and suppose that, independently for each maximal prime power p^a dividing L_n, the residue of m modulo p^a agrees with some member of S. Then L_n divides G(m) for G(X)=∏_{s∈S}(X−s). This congruence also suffices when it holds without the coordinate-by-coordinate construction.

If log h=o(log log n), every such shift admits a full matching in n^{1+o(1)} slots, uniformly over S and the choices at the prime powers. To see this, fix any ε>0 and take H=⌈n^{1+ε}⌉. Then b=n^{ε+o(1)} and h=(log n)^{o(1)}=o(b). For every nonzero slot value x=|G(−y)|,

    log(2x) ≤ log 2 + h log(1+H+n^C) ≤ (log n)^{1+o(1)}.

The truncated-divisor estimate below gives τ_n(x)=n^{o(1)}, uniformly. The sufficient Hall test applies for every fixed ε. In particular every idempotent residue m²≡m mod L_n is covered using G=X(X−1). There are exactly 2^{π(n)} such residues for n≥2: the only idempotents modulo a prime power are 0 and 1, and CRT makes the choices independent. More generally S={0,…,h−1} produces h^{π(n)} distinct shifts for h≤√n, since each maximal prime power in L_n exceeds √n. These are individually specified residue classes. A density estimate for shifts alone cannot certify a specified class.

For h≤(log n)^{a+o(1)} with fixed a≥0 the same argument gives the uniform upper exponent 1+a/(1+a) for the required width. Take any larger exponent first. Then log(2x)≤(log n)^{1+a+o(1)}, and the upper bound for τ_n(x) is smaller than b−h for sufficiently large n.

The conclusion allows exceptional prime-power components as well. For an integer polynomial G set R=L_n/gcd(L_n,G(m)), so L_n divides R G(m). If d divides m+y, then d divides R G(−y). For G(−y) nonzero, the number of possible rows is at most τ_n(R) τ_n(|G(−y)|): factor each divisor of the product canonically by first taking its gcd with R, then taking the remaining divisor of |G(−y)|. Both factors are at most n. If τ_n(R)=n^{o(1)} and G has the small nonzero slot values and degree described above, the n^{1+o(1)} result persists. In particular the idempotent case allows arbitrary residues at o(log n) exceptional primes in (√n,n], since these components occur to the first power and contribute at most 2^{o(log n)} to the number of divisors.

## The size of an exceptional family period

Let T=T(n,t) be the least positive integer with at least t divisors at most n, where t=b−r+1. For b≤n and 1≤r<b this number exists. Choose c in the interval so that |y|≤H. Map the integer coefficient vectors

    0≤a_i≤⌊(T−1)/((r+1)H^i)⌋   (0≤i≤r)

to ∑ a_i(−c)^i modulo P. A collision gives a nonzero difference polynomial of degree at most r. It vanishes at −c modulo P and has absolute value at most T−1 in every slot. The finite obstruction rules out that polynomial. Thus the coefficient map is injective, and the product of the r+1 box sizes bounds P from below.

For fixed 0<ε<1, H=n⌈n^ε⌉, and a deficient family, the box bound implies

    log P ≥ (log n)^{(1+ε)/(1−ε)−o(1)}.

Indeed, fix 1<A<1/(1−ε) and set X=exp((log n)^A). Take r=⌊log X/log H⌋. Then r=o(b), the truncated-divisor estimate gives T>X, and the logarithm of the box size is at least

    (r+1)log(X−1) − (r+1)log(r+1) − ½r(r+1)log H
       ≥ (½−o(1))(log X)²/log H.

Let A approach 1/(1−ε). The inequality for a specified shift and the resulting coefficient injection are separate from the following stronger bound that uses the period alone.

For 0<ε<1/3, Chen–Korsky's Lemma 2.1 gives |D|≥n^{3ε−o(1)}. Choose an even number of consecutive multiples L=2⌊b/2⌋ from every row. Their union lies in U, and at most κ≤max_{v≤H}τ(v)=n^{o(1)} of the row differences divide any nonzero integer gap in this interval. The cited lemma gives L³≪κ²|D|. Since D consists of divisors of P at most n, the truncated-divisor estimate now gives the stronger period-only consequence

    log P ≥ (log n)^{1/(1−3ε)−o(1)}.

At ε=1/3 the same proof forces log P to exceed every fixed power of log n for all sufficiently large n along any sequence of deficient examples. Above 1/3 the cardinality estimate itself contradicts |D|≤n. For large periods the separate pointwise polynomial test still excludes shifts satisfying a small congruence. None of these arguments treats every shift modulo L_n.

## Truncated-divisor estimate

For fixed 0<σ<1, Rankin's elementary weighting gives

    τ_n(x) ≤ n^σ ∏_{p|x} (1−p^{−σ})^{-1}.

Put Y=max(2,log x). The log of the product is O_σ(∑_{p|x}p^{−σ}). Primes p≤Y contribute O_σ(Y^{1−σ}) even when all integers through Y are included. Above Y there are at most log x/log Y prime factors, contributing O(Y^{1−σ}/log Y). Consequently if log(2x)≤(log n)^A for fixed A≥1, then

    τ_n(x) ≤ n^{1−1/A+o(1)}.

Use any σ>1−1/A first, then decrease σ to that threshold. If log(2x)≤(log n)^{1+o(1)}, use any fixed A>1 and take A down to 1. The estimate is uniform in x.

Source for the progression-union bound: K. Chen and S. Korsky, *Improved Bounds for Distinct Multiples in Intervals*, Lemma 2.1 and Lemma 3.1. https://arxiv.org/html/2607.26450v2
