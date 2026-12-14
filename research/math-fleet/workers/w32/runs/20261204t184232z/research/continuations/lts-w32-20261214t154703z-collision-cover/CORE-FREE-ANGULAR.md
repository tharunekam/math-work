# Core-loss-free angular capacity from nondividing primes alone

Classification: RESEARCH_ONLY. The preceding core-signature theorem uses P Q² and incurs a core-signature loss. Discarding all dividing primes instead yields a different, completely tag-independent capacity for actual pinned fibers, and a much weaker radius threshold than the C4 density bound.

For actual pin a and label L>0 in affine singleton ternary masks, let Q be the product of selected primes p not dividing L. At every such p the local axis equation fixes the entire opposite residue uniquely. Therefore ALL targets b on the circle, not merely those in one compatible signature, are congruent modulo Q.

For distinct b,c on the circle Q² divides N(c−b). For three distinct b,c,d, at every p|Q write c−b=p u,d−b=p v and z=b−a. Equal norm expansions give
 (2z_x−z_y)u_x+(2z_y−z_x)u_y=0 mod p
and the same for v. The gradient is nonzero because its scalar product with z is 2L mod p. Hence det(u,v)=0 mod p, and p³ divides det(c−b,d−b). Multiplying gives Q³ divisibility, without any assumption at dividing primes.

The determinant of three distinct circle points is nonzero and has absolute value at most 3L in Eisenstein coordinates. Consequently Q³>3L implies at most two targets at every pin. If k≥3, consecutive angular triples and the circumradius formula as in generation 181 imply
 k³ Q³ < 290 L.
The constant and proof do not depend on P/Q. Also Q²>4L or Q²>4R² implies at most one target. These are actual per-pin multiplicity bounds, uniform in core membership.

Suppose a positive fraction δ of complete mixed edges has Q³>12R². Every such scalar label has pinned multiplicity ≤2 since L≤4R². Summing over pins in the smaller color gives
 K≥δ n/2
for any m≤n. More generally, if Q≥R^(2/3)/(C sqrt(log n)) on a fraction δ of edges, then for large n the cubic bound gives k≤max(2,1160^(1/3) C sqrt(log n)) ≤ (2+1160^(1/3) C) sqrt(log n). Thus
 K≥δ n / [(2+1160^(1/3) C) sqrt(log n)].
Constants independent of H when δ,C are, so the required epsilon/H construction is excluded in this conditional regime even for arbitrarily large core losses. Compare the previous C4-only threshold Q≈R/sqrt(log n), much stronger than necessary for these angular fibers. The obstruction does not apply when nondividing product coverage is too small. It does not settle the exact root.

A further graph observation: within a matched residue cell for a scalar label with Q³>3L, all displacement vectors a−b lie on the origin-centered circle with fixed residues modulo Q, so there are at most two distinct vectors in the cell. Their edges form two partial translations. If the two translation vectors differ, an alternating cycle would have displacement equal to a nonzero positive integer multiple of their difference; impossible in the plane. Thus each cell graph is a forest with degree ≤2, giving edge count at most min(2m_u,2n_v,m_u+n_v−1) for a nonempty cell. This is stronger than the C4-free cap in some cell-size regimes.

angular-audit.js replays the 90 configurations with exact BigInt arithmetic, computes an unconditional-on-actual-labels support-group bound using L≤4R², and separately checks every actual pin fiber, secant and triangle determinant. It clips the previous C4 support-group cap by m times the new angular capacity. The label-conditioned strict comparisons use a coarse integer packing comparator, not all prior bounds. No numerical trigonometry is used in the certificates. Same-worker review. The finite results and all nonimprovements are preserved. Root remains open.
