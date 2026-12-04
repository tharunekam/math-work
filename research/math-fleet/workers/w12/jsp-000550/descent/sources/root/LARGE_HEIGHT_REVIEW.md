# Independent review of large-height and coefficient constraints

These are necessary conditions and completely stated subfamily exclusions
for JSP-000550. They do not eliminate every possible equal-LCM pair.

## Large-height shared-prime grid

For k>=3, m>=n+k, and M(m,k) dividing M(n,k), let
b/a=P_k(m)/P_k(n)>1 be reduced, alpha=(b/a)^(1/k), and d=deg_Q(alpha).
The frozen proof assumes log m>100k^12. It proves

    d >= k/log_2(k),
    gcd(n+i,m+j) <= m^(1/(d-3/4)) for every i,j,

and that each later term has at least d earlier neighbors for which the
gcd is greater than m^(1/(5dk)), hence greater than lambda_k. Each such
edge has a shared prime power exceeding k. Its prime base cannot serve
any other edge, because each block has length k. There are therefore at
least kd distinct shared primes.

For d=k the grid is complete, and every edge also satisfies

    gcd(n+i,m+j) > m^(1/(4k-3)).

In particular d=k for prime k. Each entry then has at least k distinct
prime factors. With Delta=m-n and H=m+n+k+1, each diagonal gives
omega(Delta+s),omega(H+s)>=k-|s| for |s|<k. No impossibility is deduced
from these large simultaneous factorizations.

The root read the proof and exact checker in
search2/original-large-height/LARGE_HEIGHT.md. Its LARGE_SHA256SUMS digest
is 0507d7fdfad5c57d38b6cc19e0956189bbdf06ccfcb5d33e769cd1b90f87bb5c.

The following points were checked independently. The defect bound
b|lambda_k/k implies v_p(b)<=log_2(k). A prime valuation in b and the
norm of alpha show k|d*v_p(b), giving the degree bound. For prime k,
irreducibility follows since every positive such valuation is less than
k. The already proved size bounds give n>m/4, alpha<3, and
|m-alpha*n|<3k.

For an arbitrary cross edge, the auxiliary polynomial uses h=d^2,
t=d-1, and s=d*h-(d-1)(d-2)/2. There are s(s+1)/2 linear constraints
and one extra unknown. The shift scalings are integral because the
ratio of the derivative products is a signed binomial coefficient.
An integer minor gives a nonzero polynomial G of total degree at most h
and degree at most d-1 in its second variable. Its coefficient bound,
after translating, is exp(9k^10). The construction ensures that the
entire integer gcd(n+i,m+j)^s divides the evaluated scaled G, not just
each separate prime-power divisor.

The leading homogeneous specialization g_0(alpha) is nonzero by the
degree bound. Multiplication by a^(d-1) makes it integral. Its algebraic
norm and all other conjugate estimates give
|g_0(alpha)|>exp(-11k^11). If G(n,m) vanished, the approximation to alpha
would force |g_0(alpha)|<exp(12k^10)/n, contradicting the height
hypothesis. Bounding the resulting nonzero integer yields the stated
upper bound for every gcd. All dimension and error margins used here
were checked; s/h>d-1/2 leaves room for the exponent d-3/4.

For each later term B, one-way LCM divisibility gives
B dividing the product of its k cross gcds. If it had at most d-1 large
edges, the product bound would have exponent less than
(d-1)/(d-3/4)+1/(5d)<1, a contradiction. For d=k, divide the same row
product by the upper bounds on the other k-1 edges to get the lower
edge exponent 1/(4k-3). The diagonal counts use distinct prime bases,
so adding them is valid.

The root actually replayed the 40 exact rational null-kernel
constructions and polynomial evaluations, including edges off both
diagonals, and 16109 dimension inequalities. The run took 4.81351s,
returned zero with empty stderr, and reproduced the frozen output
byte-for-byte. See checkpoint13-replay/large-height.receipt.json.

## Exact excluded subfamilies

The root also reviewed
search2/original-coefficient-separations/COEFFICIENT_SEPARATION.md and
its five explicitly hashed dependencies. SPARSE_SHA256SUMS has digest
ccef15beac22d74afd3062473a7d5b8e5ed0469f04eb03b78fc30e7d652b3485.

Under equality of the LCMs, a prime Delta and b<=65 are impossible at
every height and length. If Delta divides no earlier entry, the product
ratio gives Delta|(b-a). Otherwise write n+i=t*Delta. The other aligned
factor ratios are units congruent to 1 at the whole prime power Delta;
cross-multiplication gives Delta|((b-a)t-a)>0. The extreme aligned ratio
implies n+1<=Delta/(alpha-1), whence

    (b-a)t-a < (k-1)b+(b-a) < kb.

Thus Delta<kb, contradicting the previously certified equality bound
Delta>65k+1. The same proof applies to composite Delta when it divides
one earlier entry and is coprime to (i-1)!(k-i)!. It does not divide by
an unverified local unit: all denominators from the other earlier
entries are units, and cross-multiplication handles any valuations of
a,t,t+1. The singleton case is separately impossible.

The earlier prime-power separation bound gives H<2b if H is prime.
Together with the certified equality bound m>24000k and H>m, this
excludes H prime and b<=12000k at every height. The numerical constants
are used only for equality, with the archived complete finite exclusion
and prime-interval theorem as prerequisites.

Finally fix eta in (0,1/2]. If either D=Delta or D=H has a prime-power
factor at least D^(1/2+eta), the separation inequalities give
D^(2eta)<2k^2 b^2 and m<(k+1)bD. Combined with the prime-support range,
this forces log b >>_eta (log k)^(3/2)/sqrt(log log k) for large k.
Since each prime-power factor of b is at most k, its number of distinct
prime factors tends to infinity at the stated square-root logarithmic
rate. Fixing that number leaves only finitely many qualifying triples
across all lengths and heights. The finite set has not been enumerated.
This symbolic corollary has no new computational premise.
