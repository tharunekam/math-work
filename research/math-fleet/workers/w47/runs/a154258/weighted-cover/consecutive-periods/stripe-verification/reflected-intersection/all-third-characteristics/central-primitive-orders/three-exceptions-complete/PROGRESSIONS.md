# Prime representations of positive relative lower density in every three-exception progression

Fix a positive modulus M and any integer a. Among the odd primes dividing M, suppose at most three have normalized Fibonacci state period outside the regular family. The regular periods are 1, powers of two, odd prime powers and twice odd prime powers. This assumption counts distinct exceptional primes; their exponents in M are arbitrary.

Let H(n) be the least max(s,t) over all eligible original representations
```
n = p + F_s + F_t²,       s,t ≥ 2, p prime, F_s or F_t odd,
```
and set H(n)=infinity if there is no such representation. There are positive constants c and delta, depending on M and a, for which
```
#{5≤n≤X : n≡a (mod M), c sqrt(log n)<H(n)<infinity} ≥ delta X
```
for all sufficiently large X. In particular these inputs have positive relative lower density among the members of the progression. If M is odd, each of its two parity subclasses has this conclusion separately. This gives a positive-density supply of genuine prime witnesses on every stated progression; the pointwise prime-existence assertion for all n remains open.

## Verifying the local condition

When M is even write L=M and r=a mod M. When M is odd use L=2M and apply the argument separately to the two residues r=a and r=a+M modulo L. This also handles M=1. At each odd prime p dividing L prescribe the forbidden shift residue r mod p. Choose the input parity r mod 2. The regular-plus-three theorem at 5e31bf995bef1eb494802c1b90e81e48287d86d0 provides an eligible pair with S=F_s+F_t² avoiding every one of those residues. The chosen parity gives r−S odd: for even r exactly one Fibonacci term is odd; for odd r both are odd. Consequently gcd(r−S,L)=1, regardless of prime powers in L. By lifting the indices through full Fibonacci periods they can also be chosen arbitrarily large, while preserving all residue and eligibility conditions.

Already the single fixed shift gives infinitely many representations. By Dirichlet's theorem there are infinitely many odd primes in r−S modulo L. Each gives an actual n in the required residue class with the selected s,t.

## Positive density, fixed squared index and witness height

The local criterion in research/math-fleet/workers/w47/runs/a154258/local-density-height/RESEARCH.md, read at the same pinned commit, applies to every even L and r for which an eligible pair s0,t0≥2 has gcd(r−F_s0−F_t0²,L)=1. The preceding argument verifies exactly those hypotheses. In that criterion the squared index t0 is fixed, and s varies in a fixed class modulo lcm(4,π_F(L)), where π_F is the Fibonacci state period of the full integer modulus. PNT in the reduced residual class and the uniform second-moment bound for p+F_s give a positive lower density of represented inputs. Removing the short index window shows that a positive-density subset has H(n)>c_r sqrt(log n), where H minimizes over all eligible witnesses. Thus the counted inputs may all be chosen to admit a witness with one fixed squared index t_r in each parity class, even though their least simultaneous height grows.

The cited criterion measures the count against X. Dividing by the size X/M+O(1) of the original progression gives the asserted positive relative lower density. For odd M the two classes modulo 2M are disjoint. Take the smaller of the two positive height constants; the lower counts add. No common choice of the squared index across the two parity subclasses is needed.

The local proof uses Dirichlet/PNT for fixed progressions and the existing Fibonacci second-moment estimate. This analytic corollary and its finite congruence premise are presently documented mathematical results. The full assertion here does not have a stock Lean submission.
