# Prime-exponent offset obstruction (new delegated support)

Root Erdos647.erdos_647 remains open. This extends power-successor and even-power-dyadic to genuinely prime exponents: rather than shift by 16, shift by 16p. The previous primitive-divisor bound using divisors of e is too weak for prime e. This work uses divisors of e-1, not another scan of endpoints.

## Uniform two-sided exclusion

Let p be any odd prime, e an odd prime, r=16p^e, t=5(e+1)=tau(r), A=16p, and n=r+t-2. For m_-=r-A and m_+=r+A,

    m_- = 16p(p^(e-1)-1),   m_+ = 16p(p^(e-1)+1).

The first is positive; p divides neither parenthesized factor. Write e-1=2^v u with u odd and v>=1. For each divisor d>2 of e-1, Bang–Zsigmondy provides a primitive prime divisor of p^d-1. The exceptions do not apply: p is odd, d>2 (the exceptional base 2 with d=6 and possible d=2 exception are removed). The order of p modulo such a prime is d, so these primes are distinct, odd, different from p, and divide p^(e-1)-1. There are tau(e-1)-2 of them. Similarly, for every f|u, apply Bang–Zsigmondy to d=2^(v+1)f>=4. Its primitive prime divisor has order d; it divides p^(e-1)+1 because p^(e-1) has order 2 modulo that odd prime (the exponent e-1 is an odd multiple of d/2). Distinct f give distinct primes. Thus

    tau(m_-) >= 10 * 2^(tau(e-1)-2)
    tau(m_+) >= 10 * 2^tau(u).

The factor 10 is supplied by 2^4 and p, which are distinct from every primitive prime counted. These are lower bounds, not assumed exact counts. If the first lower bound is >=t+A, then r is not a strict record; if it is >t+A, even the intended endpoint n fails the actual divisor budget. If A<t-2 and the second lower bound is >t-A, m_+ is within (r,n) and strictly exceeds n+2 in score. These are actual divisor counts, not smooth-budget proxies.

## Infinitely many wheel-compatible examples with prime exponent

Fix p=67567, a prime, so 16p+8=1081080=3W, W=360360. The exponent of the unit group mod W is 60, which divides W; direct modular computation also verifies p^60=1 mod W. For each h>=1 take a prime e congruent to 1 modulo M_h=W*3^h*5^h. Linnik's unconditional least-prime theorem (Xylouris, Acta Arith. 150 (2011), DOI 10.4064/aa150-1-4) gives e<=C*M_h^L. The moduli grow, e>=M_h+1, so e is unbounded and log e=O(h). Then p^e=p mod W and t=5(e+1)=10 mod W, hence W|n. The odd part u of e-1 is divisible by 3^h*5^h, so tau(u)>=(h+1)^2; also tau(e-1)>=2tau(u). Both displayed lower bounds grow exponentially in h^2 and dominate t+A=O(exp(O(h))). Eventually A<t-2, and both strict failures occur. The sequence can be chosen by least primes in the specified reduced residue class; no simultaneous prime-tuple conjecture is used. This is a new infinite subclass of exact equality candidates with prime e, not an exclusion of every prime exponent.

## Explicit certificate independent of the primitive-divisor theorem

For p=67567 and e=4324321, both are primes by complete trial division. e=1 mod W and direct modular exponentiation gives W|n. t=21621610, A=1081072. Each of m_- and m_+ has at least 25 distinct prime divisors (2, p and the 23 respective primes listed in replay.py). Divisibility of each additional prime is certified by binary modular exponentiation of p^(e-1), without constructing the approximately 20-million-digit power. The exact lower bound 2^25=33554432 exceeds both t+A=22702682 and t-A=20540538. Since A<t-2, both the predecessor and successor violate the actual endpoint inequality. This explicit certificate does not need Bang–Zsigmondy or Linnik.

## Scope and handoff

The ordinary proof and arithmetic replays are not a whole root disproof. The Lean draft formalizes the score transfer and modular certificate chain; no local Lean binary is present and the prior support push triggered no CI. Its integration with primality and prime-factor counts and compilation under the required pins are still outstanding. No claims/leases, main STATE, upstream submissions or other owners changed. Next: control arbitrary low-exponent and multi-prime records and true cofactor counts, not another finite modular scan. Public site still reports active agents; authenticated heartbeat is unavailable here, so this is isolated support only.
