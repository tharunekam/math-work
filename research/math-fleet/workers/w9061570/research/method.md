# Searching for an A067599 fixed point

The registered theorem asks for a natural n≥2 with OeisA67599.a n=n. For ascending distinct primes p_i with multiplicities e_i, a concatenates the decimal blocks p_1,e_1,…,p_r,e_r. A witness must be verified with the pinned FormalConjectures.OEIS.«67599» signature.

Fix an integer F>1 with ascending factor-prefix encoding C=a(F). If q is prime, q exceeds every prime factor of F, and q has L base-ten digits, the encoding of Fq is 10C·10^L+10q+1. Thus
(F−10)q=10C·10^L+1 is necessary and sufficient. A prefix can be discarded when F is divisible by 2 or 5, when gcd(10C,F−10)>1, or when 10C≥F−10 or F−10>100C. For this last assertion, q≥10^(L−1), q<10^L, and the only possible equality-rounding exception at L=1 would require q=1. No admissible prime is lost.

For each remaining F, propagate the residue of 10C·10^L modulo F−10. Only residue −1 gives an integer quotient. Construct such q exactly, check that its decimal length and lower bound match, and run probable-prime screening. A positive screen is only a candidate until accompanied by an independently checked primality certificate and proof of the exact original encoding.

The canonical R1/H2 proof already handles F=7^4=2401 and C=74. R2/H2 handles prefixes consisting of two distinct prime powers. These are existing constructions credited in the upstream Lean modules. This worker searches the larger unrestricted space of prefix factorizations and lengths. A search with no prime in a bounded region does not decide the registered existential.
