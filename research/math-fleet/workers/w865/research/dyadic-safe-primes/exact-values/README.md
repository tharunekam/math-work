# Two exact least-safe-prime certificates

For a=203 and a=563 write p_j=4·2^a−1+4j and q_j=(p_j−1)/2, with j≥0. The respective first indices at which p_j and q_j are both prime are 6,787 and 40,504. The exact prime pairs and the short Pocklington witness for each p appear in targets.json. Every safe prime above 5 is 3 modulo 4, so the step-four enumeration covers every possible safe prime above the lower bound.

Run the following in this directory with Python 3.8 or later, without the optimization flag.

    python verify.py

The verifier uses the standard library. It checks that every row in prior.csv.gz is present exactly once, in order, at the expected exponent and offset. Each of its 47,291 rows gives either a proper divisor of one member of the pair or an explicit Fermat-compositeness witness. The file lists every j from zero to one before the claimed first index, inclusive. generate-prior.py can regenerate these witnesses.

For each terminal q, the ECPP certificate is a chain of rows [n,t,s,a,[x,y]]. Put m=n+1−t and q'=m/s. The checker verifies exact divisibility, q'<n, and q'>(n^(1/4)+1)². It derives b=y²−x³−ax modulo n, checks gcd(4a³+27b²,n)=1 and performs the elliptic-curve operations with exact modular arithmetic. Every denominator used is a unit modulo n. The point Q=s(x,y) is affine and q'Q is the identity. Hence for every prime divisor r of n, its reduction has exact order q' once the next chain member q' is known prime. If n were composite its smallest prime divisor would have r≤√n, contradicting Hasse's bound #E(F_r)≤(√r+1)²<q'. The terminal leaf is checked by exhaustive trial division. The trace parameter t proposes an order multiple; its being the trace of a prime-field curve is not an assumption in this argument.

For the associated p=2q+1 the verifier confirms 2^(p−1)=1 modulo p and gcd(2²−1,p)=1. For any prime divisor r of p, the multiplicative order of 2 modulo r divides 2q and does not divide 2. Thus q divides r−1 and r>√p. This proves p prime.

The certificate certifies these two numerical least-safe-prime statements. Deductions for the discriminator use the W865 structural theorem separately.

A separate Node.js BigInt implementation checks the same curves, Pocklington conditions, and all 47,291 preceding witnesses. Run `node verify-node.js`. For a=563 both implementations also accept a second independent ECPP chain with 30 steps and terminal prime 17,599. The primary chain used ten initial curves from Math::Prime::Util::GMP 0.55 and fifteen curves from the supplied JavaScript CM search. The alternative a=563 chain and the primary a=203 chain were produced directly by `node generation/generate.js Q`, replacing Q with the decimal prime from targets.json. The generated curve parameters are fully rechecked by exact integer arithmetic.
