# Checking the elliptic-curve certificates for the partition-prime witnesses

Write $A=p(n)q(n)(p(n)-q(n))$, where $p$ counts partitions and $q$ counts partitions into distinct parts. The integer certified for a row is $kA-1$. The certificate fixes that integer in its first node. The partition-count implementations and their cross-checks are included in the computation packet.

## Why one elliptic-curve node proves primality

A node supplies a putative prime $N$, an integer $t$, a positive integer $s$, a short Weierstrass coefficient $a$, and an affine point $P=(x,y)$. Set $m=N+1-t$, $q=m/s$, and $b=y^2-x^3-ax$ modulo $N$. The next node certifies $q$. At the last node a small recursive Lucas certificate certifies it.

The checker verifies all four conditions by exact integer arithmetic.

1. $m=sq$, $\gcd(N,6)=1$, and $4a^3+27b^2$ is invertible modulo $N$.
2. $Q=[s]P$ has an invertible projective denominator, and $[q]Q$ is the point at infinity.
3. Every denominator used in an ordinary addition or doubling formula is invertible modulo $N$. Equal and opposite points are handled explicitly. The checker multiplies the denominators modulo $N$ and tests one greatest common divisor for the row.
4. $(q-1)^2>4N$.

To see the implication, take any prime divisor $r$ of $N$. The discriminant check gives a nonsingular curve over the field of $r$ elements. The denominator checks ensure that all the computed point operations reduce to the ordinary group law over that field. The reduction of $Q$ has prime order $q$, since it is a finite point killed by $q$. Its $q$ distinct multiples belong to the curve.

For each of the $r$ possible abscissas the equation for the ordinate is quadratic and has at most two solutions. The point at infinity adds one, so $q\le 2r+1$. Condition 4 forces $r>\sqrt N$. A composite integer greater than one has a prime divisor at most its square root. This proves that $N$ is prime. Reading the certificate backwards proves the primality of its first node.

The number $t$ determines the explicitly checked annihilating multiple $m$. The argument uses the verified order of one point and the elementary bound on the number of curve points. Applying this verification to another certificate requires checking condition 4 independently at every node.

## Terminal prime and least multiplier

Each Lucas row factors $u-1$ into previously proved primes and supplies a residue $a$. The checker proves $a^{u-1}=1$ modulo $u$ and $a^{(u-1)/l}\ne 1$ for each prime $l\mid u-1$. Thus the multiplicative order is $u-1$. These $u-1$ distinct units exhaust the nonzero residue classes modulo $u$, which proves $u$ prime. The recursion starts at 2.

For every earlier positive multiplier $j<k$ the verifier records a proper divisor, a failed Fermat test, or a failed strong probable-prime test for $jA-1$. Each failure is a compositeness witness and establishes the claimed minimality.

## Replay

Extract the PARI-format certificate and its corresponding receipt. Keep the supplied terminal Lucas JSON next to the output. With the recorded terminal file in place, this command uses only the Python standard library.

```sh
python3 verify_order.py partition-prime-83001.ecpp.json \
  partition-prime-83001.ecpp-receipt.json replay-83001.json \
  --leaf 83001-lucas.json
```

The same command applies to each archived index after substituting that index in the filenames. The JSON receipt binds the source code, the curve certificate and the Lucas terminal by SHA-256.
