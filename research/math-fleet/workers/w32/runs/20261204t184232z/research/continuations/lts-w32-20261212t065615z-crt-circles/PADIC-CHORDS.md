# P-adic chord-product obstruction for relaxed multiblock CRT masks

Run lts-w32-20261212t065615z-crt-circles, generation 145. Research only. Worker starting head 9313ee51268057e29962e2907a10a112200395ec. Exact root claim acquired at operations commit 2337c6b25641bca1bebdee6bfd7cf0b01434c1af. This is a separate actual-fiber argument, not the previous strict tag-separation determinant bound.

## The local equal-circle chord cost

Let p be an odd prime, and let z=(x,y), z'=(x',y') be distinct integral displacements from a fixed pin with the same positive squared norm M divisible by p. Suppose z' is congruent to z modulo p and this residue is nonzero. Write z'=z+p(u,v), W=u²+v², d=xu+yv. Equality of norms gives 2d+pW=0. The exact algebraic identity
    x² W = d² - 2 y v d + M v²
implies p|W, since x is a unit modulo p (x²+y²=0 mod p and the residue is nonzero). Thus p³ divides the actual squared chord N(z'-z). In fact the exact factorization
    W(4x²-p²W-4pyv)=4 M v²
shows p^(v_p(M))|W, so the chord valuation is at least v_p(M)+2. Replacing p in the displacement step by p^s gives v_p(M)+2s, provided the displacement residue is nonzero mod p. This is strictly stronger than mere congruence of the two endpoints.

If both residues are zero, the chord squared norm is divisible by p². If one residue is zero and the other is nonzero, it is divisible by p. For distinct nonzero residues we need only the trivial valuation zero. No split-coordinate orientation or support decoding is used in these statements.

## Uniform actual-fiber theorem with two or more residue classes

For integers m>=2, r>=2 let f_r(m)=min sum_j binom(n_j,2) over r nonnegative integer counts with sum m; equivalently distribute the m objects as evenly as possible. For each p|M, suppose the target points of an actual m-point equal-distance fiber occupy at most r_p>=2 residue classes modulo p (in both coordinates). Then

    product_{i<j} N(z_i-z_j) >= product_{p} p^(3 f_{r_p}(m)).       (1)

Here the product on the right can be over ANY finite set of odd primes dividing M, varying with the actual label and pin. Proof: if no zero residue occurs, same-class pairs cost at least three powers of p, giving the bound. If there is a zero class of size a and nonzero classes of total size b=m-a, the weighted cost is at least
    2 binom(a,2)+3 sum_nonzero binom(b_j,2)+ab.
If a<=2b+1, this dominates three times the number of same-class pairs. Otherwise a>2m/3. For r>=3 the zero and mixed contribution alone is a(m-1)>binom(m,2)>=3 f_r(m); the last inequality follows by averaging independent uniform class assignments. For r=2, the cost V=2 binom(a,2)+3 binom(b,2)+ab satisfies
    4V-3m(m-2)=(a-b)²+2b²+2a.
For even m this is nonnegative. For odd m the right side is at least 3, because a-b is odd and either a>=1 or b>=1. As f_2(m)=(m(m-2)+1_{m odd})/4, this gives V>=3 f_2(m) in every case. This also covers all-zero fibers and missing classes. Multiplication over primes proves (1) by distinct prime divisibility; none of the chords is zero.

All chord squared norms are at most 4M. A sharper upper bound is the complex Vandermonde determinant: divide each z_i by sqrt(M) to obtain distinct unit complex numbers. The determinant of the matrix with columns of powers 0,...,m-1 has absolute square equal to their squared chord product; each row has squared length m. Hadamard gives
    product_{p} p^(3 f_{r_p}(m)) <= product_{i<j} N(z_i-z_j)
      <= m^m M^binom(m,2).                                      (2)
The simpler upper bound (4M)^binom(m,2) also suffices below. These are inequalities on complete attained distance fibers, not on scalar norm envelopes.

## Pair-dependent binary cover consequence

Let A,B be arbitrary disjoint finite subsets of Z² with |A|=|B|=n and cross squared norms <=X. Suppose P is any collection of odd split primes at which B has at most two residue vectors, with no assumptions of independent tag coordinates or disjointness between different tag palettes. For every actual edge, suppose the product D(M) of the primes in P dividing its squared norm M is >=d. The set of hit primes may vary with the pair. Since
    3 f_2(m)/binom(m,2) >= (3/2)(1-1/(m-1)),
an actual m-point fiber at any A pin implies
    4X >= d^((3/2)(1-1/(m-1))).                               (3)
In particular for any fixed 0<delta<3/2, along configurations with d->infinity and X<=d^(3/2-delta), all pinned fibers have bounded size (for instance m>=ceil(3/delta)+2 is excluded for sufficiently large d). Hence K>=c_delta n for the complete palette. The same result holds if only a fixed positive fraction eta of mixed edges meet the product threshold: average over A pins, retain their qualifying edges, and use the bound on the whole qualifying fibers, yielding K>=eta*c_delta*n. The conclusion does not require that a distance distinguish target tags, that a rational divisor be identical across all pairs, or that the full CRT period fit inside the physical box. The result is weaker when X is close to d², and does not cover general masks with many local residues.

For r_p variable use f_r(m)>= (m²/r-m)/2 in (2) or the crude chord bound, yielding
    log(4M) >= (3/(m-1)) sum_{p|M} (m/r_p-1) log p.
This is a weighted multiscale necessary condition for large actual fibers and can be applied just to a selected subcollection of primes. It does not assume bounded sum(log p/p). For the full-agreement crossed-corner masks (two local points per color, different Gaussian null orientation for each mixed pair) all selected primes divide every M. The prior full-agreement packing theorem controlled the scalar envelope; here actual pinned fibers are controlled at compact radii without any tag separation. No assertion of the general balanced root or historical novelty.

## Next exact experiment

Search for true same-circle target masks with two residue vectors per prime and both orientations allowed, choose A from the crossed complementary corners, and count every mixed distance, including the off-pin edges. The bounded search and explicit construction sources will follow in this continuation. Both old uncompiled biaxial/circle interfaces and the new algebraic certificates are being added to the existing research-only aggregate at the pinned toolchain. No official root checker or publication is claimed.
