# All horizontal exponents on every vertical multiple of 2,160

There is an explicit 39-prime multiplier progression such that **1 + z · 2^k · 3^(2160t)** is composite for every k,t≥0. The progression is z≡m mod M with z≥m, using the integers in [stripe-2160.json](stripe-2160.json). It has gcd(z,6)=1. This is a separate progression from the 2,520-step and four-fifths constructions.

Seventeen stationary old rows have 3^2160≡1 modulo their primes. On the 5,040 horizontal residue classes they miss precisely the 56 representatives with k≡96 or 156 mod 180. At those residues write k=k₀+180u and ℓ=2160v. Each of the 22 added rows is a monomial-character congruence ak+bℓ≡c mod e. Its horizontal and vertical periods in u,v divide 63. All 7,938 points from the two residue classes and a 63² tile are protected by the displayed phases. Multiplicity and single-prime witnesses are checked independently. In particular every retained repair row is needed by this particular table. CRT preserves the old and new phases simultaneously, and every listed divisor is smaller than m.

Run `python3 stripe_2160.py` for a standard-library arithmetic replay. `Stripe2160.lean` transports the two exact finite checks to the nonnegative plane using the previously proved affine-fiber theorem.
