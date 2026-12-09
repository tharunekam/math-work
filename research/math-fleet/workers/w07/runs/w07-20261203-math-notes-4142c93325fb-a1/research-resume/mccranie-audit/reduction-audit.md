# McCranie's odd-hyperperfect conjecture

## Scope and notation

Let `k > 1` be an odd integer, let `n` be a positive integer, and let
σ denote the sum of all positive divisors. The equation is

    k σ(n) = (k+1)n + k−1.                                      (1)

Write S_a(p) = 1+p+⋯+p^a and G_a(p) = S_a(p)/p^a = 1+1/p+⋯+1/p^a.
Write ω(n) for the number of distinct prime divisors. All the arguments
below are independent of any finite scan. McCranie's conjecture asks for
the classification for all k and all n.

## Prime divisors and the Euler factor

The value n=1 does not solve (1). If n is prime, the equivalent equation
n−1 = k(σ(n)−n−1) gives n−1=0. Thus n is composite. If a prime p divides n,
n/p is a nontrivial proper divisor, so n−1 ≥ kn/p. Hence p>k. In
particular n is odd and coprime to k. A prime power cannot solve (1)
because the sum of its nontrivial proper divisors is divisible by its
prime, whereas n−1 is congruent to −1 modulo that prime. Also
gcd(n,σ(n))=1, since any prime dividing both would divide k−1 by (1).

Subtracting 2k in (1) gives

    k(σ(n)−2) = (k+1)(n−1).                                     (2)

Both factors on the right are even, so σ(n) ≡ 2 modulo 4. For each odd
p, S_a(p) is even exactly when a is odd. Since exactly one power of 2
divides σ(n), exactly one prime q occurs in n to an odd exponent e. If
q ≡ 3 modulo 4, adjacent powers 1,q in S_e(q) pair to 0 modulo 4,
which is impossible. Thus q ≡ 1 modulo 4, and S_e(q) ≡ e+1 modulo 4
forces e ≡ 1 modulo 4. Consequently

    n=q^e m²,   gcd(q,m)=1,   q ≡ e ≡ 1 (mod 4).                (3)

It follows that n ≡ 1 modulo 4. Equation (2) now gives σ(n) ≡ 2
modulo 8. In all these congruences division by the odd k is valid.

## Classification for two distinct prime divisors

Suppose n=p^a r^b with primes p<r and positive a,b. Thus p≥5 and
k≤p−2. By (1), σ(n)/n > (k+1)/k, while each local factor is strictly
smaller than the infinite geometric sum p/(p−1) or r/(r−1). Hence

    d = kpr−(k+1)(p−1)(r−1) = (k+1)(p+r−1)−pr ≥ 1.

In particular r(p−k−1)<(k+1)(p−1) and p−k−1≥1. This gives
r<(p−1)² and therefore r≤p(p−2). Clearing the two geometric
denominators in (1) gives exactly

    d = kp/r^b + kr/p^a + ((k−1)(p−1)(r−1)−k)/(p^a r^b).        (4)

If a≥3 and b≥2, the last term is strictly less than
p²r/(p³r²) = 1/(pr) < 1/p². The first two terms are bounded by
f(r)=(p−2)(p/r²+r/p³). Its second derivative is 6p(p−2)/r⁴>0,
so its maximum on [p,p(p−2)] is attained at an endpoint. One obtains

    f(p)      = 1−1/p−2/p²,
    f(p(p−2)) = (p−2)²/p² + 1/[p(p−2)] ≤ 1−1/p.

For the last inequality, the difference between the right side and
the middle expression is (3p²−11p+8)/[p²(p−2)] =
(p−1)(3p−8)/[p²(p−2)]>0. Thus (4) would give d<1. This excludes
every pair with a≥3 and b≥2.

To cover the other exponents, clearing only r−1 gives

    r^b [krS_a(p)−(k+1)p^a(r−1)] = k S_a(p)+(k−1)(r−1).         (5)

The right side is positive, so the integer in brackets is at least one.
If a≤2 then

    r^b ≤ (r−2)(r²+r+1)+(r−3)(r−1) = r³−5r+1 < r³.

Thus b≤2 in that case. If b=1, interchange p and r in (5) to obtain

    p^a ≤ k(r+1)+(k−1)(p−1) ≤ (p−2)(r+p)
        ≤ (p−2)(p²−p) < p³.

Together the three cases establish a,b≤2. By (3) the exponent pair is
1,2 in some order. Write n=P²Q, where P and Q are distinct primes.
The nontrivial proper divisors of n sum to (P+1)(P+Q). Thus

    Q[P²−k(P+1)] = kP(P+1)+1.

Modulo P+1 this forces Q≡1, so Q=t(P+1)+1 for a positive integer t.
In particular P<Q, and the bound proved above applies with p=P,r=Q.
Dividing the original equation by P+1 gives

    k(t+1)(P+1) = P−1+tP²,

which implies t≡2 modulo P+1. Since Q<(P−1)², t<(P−1)²/(P+1)<P,
so t=2. Substitution gives k=(2P−1)/3 and Q=2P+3. Thus the two-prime
case is exactly

    P=(3k+1)/2,   Q=3k+4,   n=P²Q.

Conversely these two primes yield (1) by the same algebra.

## Bounding the Euler prime for each particular square part

Put M=m², S=σ(M), A=(k+1)M−kS in (3). Equation (1) gives

    A q^e = kS S_{e−1}(q)−(k−1) > 0.

Multiplying by q−1 and rearranging produces

    q^e[(k+1)M−qA] = kS+(k−1)(q−1).                            (6)

Consequently A≥1, q<(k+1)M/A, and q^e≤kS+(k−1)(q−1). Each M has
only finitely many possible k since every prime of m is >k and m>1.
Together these observations make the scan finite for each M. They give
no global bound on m. Any counterexample has at least two distinct
primes dividing m, by the classification above.

## An effective finiteness result for fixed k and bounded ω

**Theorem.** For each odd k>1 and positive integer R, one can compute
a rational δ(k,R)>0 such that every n of the form (3) with all prime
factors greater than k and ω(n)≤R satisfies

    |σ(n)/n − (k+1)/k| ≥ δ(k,R).

In particular every solution to (1) with these k,R satisfies

    n ≤ floor((k−1)/(k δ(k,R))).

**Separation.** Put T=(k+1)/k. Suppose a sequence of admissible n has
σ(n)/n tending to T. By taking subsequences, fix the number s≤R of
prime factors and the index of the Euler prime among the primes in
increasing order. For each of these finitely many indices, the prime
is constant or tends to infinity. At every constant prime, the exponent
is constant or tends to infinity. These subsequences exist because a
sequence of positive integers has a constant subsequence or an
unbounded subsequence tending to infinity. The finite set of limiting
local factors is as follows.

| Behavior of a prime-power factor | Limit of its abundancy |
| --- | --- |
| Prime tends to infinity, exponent arbitrary | 1, since 1≤G_a(p)<p/(p−1) |
| Prime p fixed, exponent tends to infinity | p/(p−1) |
| Prime p and exponent a both fixed | G_a(p) |

Multiply the limiting factors to obtain a positive rational L=T.
No assertion about continuity of a 2-adic valuation under real limits
is needed. Take the valuation of the displayed rational product *after*
passing to its real limit. Fixed prime powers in the last row contribute
in total at most one to v₂(L). Only the Euler prime can contribute a
positive valuation and then its contribution is exactly one. Every
factor in the middle row contributes −v₂(p−1)≤−1. Every factor in
the first row contributes zero. If the middle row is nonempty, then
v₂(L)≤0, while v₂(T)=v₂(k+1)≥1. This is impossible, including when
the Euler exponent grows at a fixed prime or the Euler prime itself
tends to infinity. If the middle row is empty, L=σ(B)/B where B is the
product of the prime powers in the last row, with B=1 permitted. Then
kσ(B)=(k+1)B implies k divides B, impossible because every prime
factor of B exceeds k and k>1. These cases also rule out a constant
sequence whose abundancy equals T. The distance from T is positive.

**Computable certificate.** For each integer H≥max(k,2), create
finitely many profiles by choosing s≤R, the Euler index, and a type
for each prime power in increasing-prime order. Enumerate all primes
with k<p≤H and allow an additional symbol for a prime exceeding H.
Keep distinct finite primes and put all prime-tail symbols after them.
At an exact prime, enumerate each admissible exponent through H and
also a symbol for exponents larger than H. An ordinary exact exponent
is even and positive. An exact Euler prime is 1 modulo 4, and an exact
Euler exponent is 1 modulo 4. These distinctions apply even when the
other coordinate is a tail. A prime-tail factor requires no exponent
test because its interval encloses every exponent.

Assign a closed rational interval to each slot.

| Profile entry | Interval | Representative for the termination proof |
| --- | --- | --- |
| Exact p,a | [G_a(p),G_a(p)] | G_a(p) |
| Exact p, exponent >H | [G_H(p),p/(p−1)] | p/(p−1) |
| Prime >H | [1,(H+1)/H] | 1 |

Multiply the lower endpoints and upper endpoints separately. The
resulting closed intervals cover all admissible abundancies, including
every infinite exponent tail at a fixed base. If none contains T,
take δ to be the minimum distance between T and any interval. All
comparisons are rational. The hyperperfect bound follows directly from
σ(n)/n−T=(k−1)/(kn). If any interval contains T, repeat with H doubled.

To see that the procedure terminates, each local interval has width
at most 1/H. For the exponent tail its width is 1/[(p−1)p^H].
All endpoints are between 1 and 2, so product intervals have width at
most R 2^(R−1)/H by telescoping the difference of two products.
If intervals contained T for arbitrarily large H, the corresponding
products of slot representatives would converge to T. Extract
subsequences as before, treating a prime-tail symbol as an infinite
prime and an exponent-tail symbol as an infinite exponent. A genuinely
finite prime in the profiles can also grow without bound as H increases,
in which case its representative tends to 1. For a fixed prime, the
same applies to growing finite exponents and the representative tends
to p/(p−1). The possible limiting products are exactly of the three
types already considered and none equals T. This argument works for
the interval overapproximations even without choosing an actual integer
from each box. The search for a certificate must therefore terminate.
No particular cutoff or runtime is asserted here.

## Why the congruences allow arbitrarily many prime factors

Even the congruence σ(n)≡2 modulo 8, the coprimality gcd(n,σ(n))=1,
the congruence n≡1 modulo k, the bound on the least prime and the
strict inequality σ(n)/n>(k+1)/k together admit arbitrarily large
ω. For k=3 take any finite set P of primes greater than 3 containing
5 and 7 and excluding 37 and 73. Let L be a positive common multiple
of 8 and of t(t−1) for all t in P∪{73}. Set

    n = 73 ∏_{p∈P} p^L.

Each S_L(p) is 1 modulo 8, since p²≡1 modulo 8 and the nonconstant
terms pair to (L/2)(p+1) modulo 8. Thus σ(n)≡74≡2 modulo 8. For
every prime t in the support, S_L(p)≡1 modulo t. If t=p this is
immediate. If p≡1 modulo t use t|L. Otherwise use t−1|L and the
geometric sum modulo t. Also no prime in the support divides 74,
so gcd(n,σ(n))=1. Since 73≡1 modulo 3 and L is even, n≡1 modulo 3.
Finally σ(n)/n≥(1+1/5)(1+1/7)=48/35>4/3. This construction illustrates
the limits of these necessary conditions. It provides no solution to (1).

## Literature and unresolved quantifiers

McCranie's Theorem 1 gives the prime-pair construction and his Conjecture 1
asks for its converse. [McCranie, A Study of Hyperperfect Numbers](https://cs.uwaterloo.ca/journals/JIS/VOL3/mccranie.html)

Sequential compactness for bounded-prime-factor finiteness theorems in
the theory of sums of divisors has a published treatment.
[Paul Pollack, Finiteness theorems for perfect numbers and their kin](https://www.pollack-math.net/dickson-fixed.pdf)

Alekseyev studies the general equation aσ(n)=bn+c with a supplied
bound on n. [Max A. Alekseyev, Computing bounded solutions to linear Diophantine equations with the sum of divisors](https://arxiv.org/abs/2601.17832)

No priority claim is made for any reduction or finiteness statement.
The effective theorem is conditional on fixing both k and R. It supplies
no result eliminating all solutions of support size at least three,
even for one fixed k with unrestricted support. A single counterexample
has finite parameters and is compatible with the finiteness theorem.
