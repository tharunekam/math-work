# Hierarchical prime blocks: exact complete palettes

Research-only ordinary proof. Complements UNEVEN-BLOCKS.md in a very high-height regime. Same coupled-pair construction and notation as COUPLED-PAIRS.md. Write t=2b, z_j=u_j conjugate(gamma_j)/gamma_j, so w_j=G z_j and |z_j|=1. Assume the chosen blocks are ordered with the explicit dominance condition
  Q_j > 64 (j-1)^2 product_{k<j} Q_k     (2<=j<=t).
There is no upper height constraint. One can choose arbitrarily separated blocks satisfying it, with growing active weighted split-prime mass. This is a sufficient condition, not a necessary condition.

## Exact norm decoding, not merely a necessary congruence

For two attained digit difference patterns d,e of either alphabet, equality of actual squared norms is equivalent to
  sum_j |d_j|^2 = sum_j |e_j|^2
and
  d_j conjugate(d_k) = e_j conjugate(e_k) for every j>k.
The reverse implication follows by expanding the squared modulus of sum d_j z_j.

For the forward implication write the equality after dividing by P as
  C + sum_{j>k} [c_jk z_j/z_k + conjugate(c_jk) z_k/z_j] = 0,
where C=sum |d_j|^2-sum |e_j|^2 is an integer and c_jk=d_j conjugate(d_k)-e_j conjugate(e_k).
Use downward induction on j, assuming all coefficients of pairs whose larger index exceeds j have vanished. For any Gaussian prime pi dividing gamma_j, all z_k,z_k^{-1} with k<j have denominators prime to pi. The term z_j has exactly one pole at pi; its inverse has a zero. Multiply the remaining identity by gamma_j and reduce modulo pi (all remaining denominators are units there). The nonzero common factor u_j conjugate(gamma_j) cancels. We obtain
  sum_{k<j} c_jk/z_k = 0 mod pi.
After clearing the product of conjugate(gamma_k) over k<j, this says pi divides the Gaussian integer
  H_j = sum_{k<j} c_jk conjugate(u_k) gamma_k product_{l<j,l!=k} conjugate(gamma_l).
Every prime factor of gamma_j divides H_j, hence gamma_j divides H_j. Each |c_jk|<=8 (line integer digits) or <=4 (triangle). Therefore
  N(H_j) <= 64 (j-1)^2 product_{k<j} Q_k < Q_j.
A nonzero Gaussian multiple of gamma_j has norm at least Q_j, so H_j=0. Reduce this exact identity modulo any Gaussian prime above a chosen rational prime dividing conjugate(gamma_k), k<j. Only the k term can survive; its remaining factors are units. Thus that Gaussian prime divides c_jk. For the line alphabet c_jk is an integer with absolute value <=8, so rational p>16 cannot divide it. For the triangle alphabet its norm is <=16<p. In either case c_jk=0. Descend until all coefficients are zero, then C=0. This proof requires squarefree disjoint split primes as in the construction. It does not assume randomly distributed residues or generic scalar equality.

## Classification of actual attained labels

If a mixed pattern has support at least two, its support is recovered from the nonzero pair products. For support at least three the magnitudes are recovered by |d_j|^2=|d_j conjugate(d_k)| |d_j conjugate(d_l)| / |d_k conjugate(d_l)| for distinct active indices. Pair products then determine the pattern up to one common unit-modulus complex factor. For line digits this factor is +/-1; for triangle digits it is a Gaussian unit, since the possible same-length nonzero differences are unit multiples.

If support is exactly two, both active positions must lie in one pair (two different one-change pairs would give even parity); the local opposite word differing in both letters is precisely the reversed pair. The differences are (v,-v), so pair products identify their magnitudes and the same unit-orbit classification holds. Support one has all pair products zero and exactly two possible squared norms, P and 4P for line or P and 2P for triangle. These cannot equal any support>=2 label. All such labels and orbits are attained because the local odd/even difference sets are disjoint.

## Exact formulas
For line, total symmetric odd patterns V=(19^b-(-5)^b)/2. Negation freely pairs them, and the 4b sign-orbits with support one merge to exactly two labels. Hence
  K_line = (19^b-(-5)^b)/4 - 4b + 2.

For triangle, total symmetric odd patterns V=(31^b-(-5)^b)/2. A local pattern and its multiplication by i are both attainable precisely for zero and 12 opposite-bit patterns: one-coordinate changes by +/-1 or +/-i (eight patterns), or (v,-v) with v one of the four Gaussian units (four patterns). In each case rotation preserves bit. This finite assertion is directly enumerated from the six allowed local words, with exact Python and Lean interfaces. Thus U=(13^b-(-11)^b)/2 is the number of odd global patterns whose i-rotates are also attained. Negation is free; the number of unit orbits intersecting the actual patterns is V/2-U/4 (four elements when the i-rotate is allowed, two otherwise). There are 4b such orbits of support one: for each of 2b coordinates one unit-length orbit and one diagonal-length orbit. They merge to two labels. Therefore
  K_triangle = (31^b-(-5)^b)/4 - (13^b-(-11)^b)/8 - 4b + 2.
These are exact counts of all mixed squared distances; the ordinary distance count is identical since square root is injective on nonnegative labels.

For b=1,2,3,4 these formulas give line 4,78,1736,32410 and triangle 4,222,7028,228970, matching the complete attained spectra in all 22 recorded configurations (although those finite configurations need not satisfy the sufficient hierarchy condition). In particular the equal-norm local construction does not give a root solution either at unpadded/controlled heights or at superincreasing block heights. Exceptional scalar norm collisions in the intermediate regime are the remaining possibility for this complete family.

## Review
The residue calculation uses the pole at pi dividing gamma_j, not the pole at its conjugate, and the opposite conjugate in the final coefficient extraction. The dominance threshold follows from the norm of an ACTUAL cleared sum rather than an upper-envelope palette. In triangle case a nonzero coefficient can have norm 16, so p>16 is essential for the stated proof. The two-coordinate support case depends critically on the parity-coupled distinct-letter alphabet and would not automatically hold for arbitrary masks. The theorem makes no claim about all balanced subsets, all prime block choices, or the full root. No external reviewer.
