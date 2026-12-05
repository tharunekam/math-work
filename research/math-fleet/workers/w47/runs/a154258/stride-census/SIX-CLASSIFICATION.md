# Which primes can cover five stride-six positions?

For two primes p and q, consider the property that for every starting index s and every pair of forbidden residues a modulo p and b modulo q, some index i in {0,1,2,3,4} satisfies both F(s+6i) ≠ a modulo p and F(s+6i) ≠ b modulo q. The exact criterion is that neither prime belongs to {2,3,19}. The primes may coincide.

## Sufficiency

A repeated pair of consecutive Fibonacci residues at distance 6k can be run backwards to the state (0,1). This forces the prime to divide gcd(F(6k),F(6k+1)−1). For k=1,2,3,4 these four values are 4, 8, 76 and 144. Hence for every prime outside the three exceptions all five Fibonacci states are distinct. Their indices have the same parity. Cassini's identity then gives a quadratic equation for the successor whenever the first coordinate is fixed, allowing at most two states over the prime field. Each forbidden residue therefore removes at most two positions. Two such residues leave at least one of the five positions.

## Necessity for every partner

* Modulo 2, the five terms beginning at s=0 are all zero.
* Modulo 19, beginning at s=15 gives the residues 2,2,15,2,2. For any partner q, forbid F(27) modulo q to remove the remaining middle position.
* For 3 and an arbitrary prime q, let T≥16 be a common period of the Fibonacci states modulo 3 and q, and take s=T−15. The five indices relative to T are −15,−9,−3,3,9. At an odd index j, reflection at a period gives F(T−j)=F(j) in the corresponding residue field. Thus the five residues modulo 3 are 1,1,2,2,1. Both remaining positions are equal to F(3)=2 modulo q. The pair of forbidden residues (1 mod 3, 2 mod q) covers all five.

Swapping the two primes gives the same conclusions. This classification concerns a fixed family of five shifts. It supplies a local criterion used in studying covering steps, and leaves the all-integers A154258 conjecture open.

The formal sources are `StateEscape.lean` and `StateExceptions.lean`; their checker status is tracked in the worker record.
