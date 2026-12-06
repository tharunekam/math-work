# The fixed base three limit is equivalent to two prime distribution assertions

Let a(n) be the least modulus distinguishing 2·3^T_k for k=1,…,n, with T_k=k(k−1)/2. Call p a safe prime if p=2q+1 with q prime. Then the following assertions are equivalent:

* a(n)/n tends to 4.
* There are finitely many Fermat primes and the safe primes form an infinite sequence with consecutive ratios tending to 1.

Under these equivalent conditions, a(n) is eventually **exactly** the least safe prime ≥4n−1. If there are infinitely many Fermat primes, liminf a(n)/n=1. These conclusions concern the actual least modulus, including every composite competitor.

More precisely, for n≥1024 let B(n) be the least of all safe primes ≥4n−1 and Fermat primes ≥n+1, with value +∞ if the set is empty. Whenever B(n)<5n−10, a(n)=B(n). Otherwise a(n)≥5n−10. This is an unconditional effective criterion.

## Triangular collisions for a unit

For a modulus m set M=m/gcd(m,2). Separating 2c^T_k modulo m means separating c^T_k modulo M. If gcd(c,M)=1 write t=ord_M(c), with order 1 at M=1. Let L(t) be the largest separated prefix. For j>k write A=j−k and B=j+k−1. They have opposite parity and 2(T_j−T_k)=AB. Conversely opposite-parity positive A<B give indices j=(A+B+1)/2 and k=(B−A+1)/2. Any product divisible by 2t has a pair of divisors of its two factors whose product is exactly 2t and whose parities are still opposite: allocate each prime-power valuation of 2t between the factors and keep the entire two-part on the even side. Reordering the reduced pair if necessary gives a collision no later. Thus

    L(t)=min_{o odd, o|t} (o+2t/o−1)/2.                         (1)

In particular L(2^a)=2^a, L(q)=(q+1)/2 for an odd prime q, and L(t)≤L(t') when t divides t'. For any even t=2^a b with b≥3 odd, choosing o=b gives L(t)≤t/3+1: indeed (b−3)(2^(a+1)−3)≥0.

## Elimination of nonunits for every sufficiently large least modulus

This paragraph also works for every admissible signed c≡±3 modulo 8. For e≥3 the order of c modulo 2^e is 2^(e−2): v₂(c²−1)=3, then each squaring increases the valuation by one. It follows from (1) that a modulus 8·2^ceil(log₂ n) separates n terms for n≥2. Consequently the least modulus m≤16n and also m≥n by pigeonhole.

Write M=sv where s is prime to c and all primes dividing v divide c. Assume v>1. Choose the least J for which v divides c^T_J. Then J≤2+√(2m), since each required prime-power exponent is at most m. Among indices ≥J, residues are distinguished entirely by the unit component of modulus s. Let t=ord_s(c). Take opposite-parity factors A<B of 2t attaining (1). If (B−A+1)/2≥J, the first unit collision is also a collision modulo M. As s is odd or 2s restores the removed factor 2, the smaller modulus s (odd case) or 2s (even case) separates every prefix that m separates. It really is smaller since c is odd and v≥3. This contradicts minimality of m.

In the remaining case A≤√(2t), B≤√(2t)+2J and B−A<2J. Choose the least positive odd integer h with hB≥A+2J−1. The pair A,hB gives a full collision with both indices at least J. Since hB<A+2J−1+2B, separation forces n≤A+B+J≤2√(2m)+3J≤5√(32n)+6. This fails for n≥1024. Thus every least modulus at those n is a unit problem after removing gcd(m,2).

## Composite competitors

If m=2s or 4s for odd s, the odd powers of the odd base distinguish no more terms than the modulus s already distinguishes: M=s or 2s, and the latter has a trivial mod-2 component. For m=2^e s with e≥3 and odd s>1, the order modulo M divides the least common multiple of the orders modulo 2^(e−1) and s. The order bound for the first is 2^(e−3) when e≥4 and at most 2 when e=3. For e=3 use lcm(2,φ(s))=φ(s)≤s. For e≥4 the product bound 2^(e−3)φ(s)≤m/8 suffices. Thus L(t)≤t≤m/8. For m a pure two-power of size ≥16 the exact order gives the same m/8 bound.

For an odd prime power m=p^e, e≥2, use L(t)≤L(φ(m)) and the odd divisor p^floor(e/2) in (1). This gives L(t)≤(3/2)m^(2/3), which is below m/5 for m≥1024. For odd m with at least two distinct prime factors the Carmichael exponent λ(m) is even and at most φ(m)/2. If its odd part exceeds one, (1) gives L(t)≤λ(m)/3+1≤m/6+1. If λ(m) is a power of two, m is a squarefree product of odd primes. The order of c modulo m is already attained modulo one of its prime factors because the component orders are all powers of two. Such m cannot be least. This proves, in particular, a uniform asymptotic restriction on all admissible signed bases. Every sufficiently large least modulus below (6−ε)n must be prime.

## Prime moduli for the base 3

Let p≥1024 be prime, p−1=2^a b with b odd. If b=1 then p is a Fermat prime: primality of 2^a+1 forces a to be a power of two. Every Fermat prime ≥5 is 5 modulo 12, hence 3 is a quadratic nonresidue modulo p. Its order is p−1, since all smaller divisors of p−1 divide (p−1)/2. The prefix length is p−1.

If a=1 and b=q is prime, p is safe. For q>3 one has q≡5 modulo 6 and p≡11 modulo 12, giving (3/p)=1. The order is q since 3≠1 modulo p. The prefix length is (q+1)/2=(p+1)/4.

For a=1 with odd b composite, write b=A B, 3≤A≤√b≤B. Choose o=B in (1) for t'=p−1. This gives L(t)≤b/6+2√b≤p/5+2 for p≥1024. For a≥2 and b≥5 use o=b. Since (b−5)(2^a−5/2)≥0, L(t)≤2^a+b/2−1/2≤(p−1)/5+2. Finally a≥2,b=3 gives p≡1 modulo 12, so 3 is a quadratic residue and t divides 3·2^(a−1). Choosing o=3 gives L(t)≤2^(a−1)+1≤p/6+1. These alternatives exhaust every prime.

At n≥1024 all least moduli other than safe or Fermat primes consequently satisfy n≤m/5+2. For the two exceptional types the exact prefix lengths above prove the criterion with threshold 5n−10, without assuming any prime distribution result.

## Equivalence

If there are infinitely many Fermat primes, n=p−1 gives n≤a(n)≤p along an unbounded sequence, proving the liminf claim. If a(n)/n→4, there are therefore only finitely many Fermat primes. Eventually a(n)<5n−10 and the criterion forces a(n) to be the least safe prime ≥4n−1. There are infinitely many such primes. For real x→∞ take n=ceil((x+1)/4); a safe prime exists between x and (1+o(1))x, proving the consecutive-ratio assertion (take x just above each safe prime). Conversely that ratio assertion supplies a safe prime (1+o(1))4n above 4n−1. After the final Fermat prime the criterion gives the asserted exact minimum and limit.

The full registered conjunction also quantifies over arbitrary admissible signed bases. Neither the safe-prime gap assertion nor finiteness of the Fermat primes is proved here. The finite search and this equivalence do not amount to a solution or disproof of the registered statement.
