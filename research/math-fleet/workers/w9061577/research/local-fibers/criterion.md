# Complete integral local-solubility criterion for the signed half-pair-sum fiber

Fix any integer n and any nonzero j. Under x=2a+1, y=2b+1, z=2c+1, j=a+b+1 and r=a−b, the equation for three pyramidal numbers gives

    z³−z + 6j r² = A,   A = 24n−2j(j²−1).

One needs z odd and j+r odd. The following criterion accounts for all congruence obstructions at every modulus for fixed j.

**Proposition.** This system has solutions over each ring of p-adic integers, including the prescribed parity at 2, if and only if T³−T−24n has a root modulo every prime p≥5 dividing j.

Necessity follows by reducing the displayed equation modulo p. For sufficiency consider four cases.

* At 2 choose r=0 if j is odd and r=1 if j is even. Then A−6jr² is divisible by 8. The map u↦u+6u²+8u³ is surjective on the 2-adic integers by Hensel's lemma since it induces the identity modulo 2 and has odd derivative. Substituting z=1+4u gives z³−z=8(u+6u²+8u³).
* At 3 set r=0. The right side A is divisible by 3 and the derivative of z³−z−A is −1 modulo 3, yielding a 3-adic solution.
* For p≥5 dividing j, the hypothesis gives a root of z³−z−A modulo p. If it is repeated, the remaining root of the monic cubic is rational over the residue field and simple. A triple root is impossible since z³−z−A and its first two derivatives cannot vanish together in characteristic at least 5. Set r=0 and lift a simple root.
* For p≥5 not dividing j, if z³−z−A has a repeated root, it lies in the residue field (there is only one double root, fixed by Frobenius), and the remaining simple root lifts as above. In the squarefree case the elementary value-set bound below supplies an affine solution. It is smooth, since a vanishing r derivative would give r=0 and a common zero of the cubic and its derivative. Fix the coordinate corresponding to the other partial derivative and apply Hensel's lemma at the unit derivative.

**Elementary value-set bound.** The map f(z)=z³−z occupies at least (p+1)/2 elements of the prime field for p≥5. Write m(t) for the size of its fiber over t. A collision at distinct z,w requires z²+zw+w²=1. This conic has at most p+1 affine points. To check this directly, write (z,w)=(1+s,hs) for the p nonvertical directions from (1,0). A second point requires (2+h)+s(1+h+h²)=0 and s≠0. Each direction contributes at most one; the tangent h=−2 contributes none since 3≠0. On the vertical line z=1 there is just one further point at w=−1. Counting also the base point gives at most p+1. Consequently sum_t m(t)²≤2p+1 after adding the p diagonal collisions. Cauchy–Schwarz gives |image f|≥ceil(p²/(2p+1))=(p+1)/2. The set {A−6jr²} also has (p+1)/2 elements when p does not divide 6j, so the two sets meet.

Each local solution gives residues at all powers of that prime. CRT combines the residues into a solution at any positive integer modulus. Over the reals, one can take r=0 and a real root of the monic cubic. Hence exclusions by the Mordell–Weil computation on locally admissible j concern genuinely global arithmetic.

For n=8782, T³−T−210768 has no root at exactly
5,7,11,13,17,23,31,37,41,47,53,59,61 among primes ≤64. These force 82 out of the 128 nonzero signed j with |j|≤64 to fail the criterion; 46 pass. The source prints both lists and cross-checks the positive cases against the parity and divisibility test modulo 24|j|.

Reference for [Hensel's lemma](https://kconrad.math.uconn.edu/blurbs/gradnumthy/multivarhensel.pdf).
