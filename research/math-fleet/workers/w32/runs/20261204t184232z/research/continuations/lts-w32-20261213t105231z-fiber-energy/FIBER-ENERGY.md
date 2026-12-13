# Two-sided pinned collision energy: the full subperiod power obstruction
Research only, Erdos661.erdos_661. Ordinary proof, not the root.

## Hypotheses
A,B disjoint subsets of Z^2, each n>=1, contained in the disk of radius R about any common center. K is the number of actual mixed squared distances. P=product of pairwise coprime odd split prime powers q=p^e, P>1. At each q, both colors occupy subsets of opposite rectangle diagonals in split coordinates modulo q. Precisely the two allowed residues within either color have difference of norm a unit modulo p, and every allowed mixed difference has norm zero modulo q but is nonzero modulo p. One allowed residue need not be occupied. The linear split map is invertible mod q; equivalently these conditions can be imposed directly in ordinary Cartesian coordinates.

**Theorem.** If 2R<P, set Delta=log(P/(2R))>0. Then
K >= n / (1+(3/2-1/n) log(P)/Delta).
In particular, for every fixed delta>0, 2R<=P^(1-delta) implies K>=n/(1+3/(2delta)). This improves the preceding one-pin three-quarter-power radius obstruction to every fixed power below the full period. More generally, a root-scale family satisfying these hypotheses and 2R<P must have Delta/log(P)=o(1/sqrt(log n)). This is a necessary condition only; no construction at the boundary is inferred.

## Secant and bisector counting
For an unordered distinct target pair b,c in B put h=c-b=g*u with g=gcd(|h_x|,|h_y|)>0 and u primitive. Let Q be the product of q where b and c have the same residue. Let M=M(b,c) be the number of pins a in A with N(a-b)=N(a-c). If M>0, for each such pin 2(a-b) dot u = g*N(u).
For q|Q, q|g and q is odd; q| (a-b) dot u. Moreover N(a-b)=0 mod q and at least one coordinate of a-b is a unit mod q. The identity
x^2 (u_x^2+u_y^2)=(x*u_x-y*u_y)(x*u_x+y*u_y)+y^2(x^2+y^2)
(and its swapped version) implies q|N(u). Thus Q|N(u), and |u|>=sqrt(Q). Primitivity ensures u is not zero mod p for any p. For any two pins a,a' on the same bisector, (a-a') dot u=0. At each q|Q, reducing modulo p shows the difference is isotropic (the perpendicular complement of the nonzero isotropic vector u is its own isotropic line). The two allowed A tags have nonisotropic difference mod p, so all pins must share the same A tag mod q. No assumption about higher powers of g is needed.

Write the bisector's integer points relative to a fixed pin as a0+t*(-u_y,u_x), t integer, by primitivity. The tag equality at every q|Q forces Q|t by Bezout, so t=Q*s. For q|P/Q, Q is invertible modulo q and the primitive direction has a unit coordinate modulo q: the map s mod q -> a mod q is injective. At most two s residues occur. If M>=2, the M distinct s lie in an interval of length at most 2R/(Q*|u|)<=2R/Q^(3/2). For each q|P/Q, at least binom(M,2)-floor(M^2/4) of the unordered s differences are divisible by q, so
(2R/Q^(3/2))^binom(M,2) >= (P/Q)^(binom(M,2)-floor(M^2/4)).
The RHS follows by multiplying actual nonzero differences and using coprimality. Since the exponent ratio is at least (M-2)/(2(M-1)), taking logarithms gives
log(2R) >= log Q + (log P)/2 - log(P/Q)/(2(M-1)).
Multiplying by M and using M/(2(M-1))<=1 yields
M log Q <= M(log(2R)-log(P)/2)+log P.
For M=1 this also holds: all mixed norms are positive multiples of P, so 2R>=sqrt(P). For M=0 it is trivial. The simpler pair-specific bound M<=1+floor(2R/Q^(3/2)) also follows.

## Weighted double count (the gain over one-pin estimates)
For each pin a partition B by actual squared-distance labels. Write m_(a,l) for a fiber size. Define T=sum_(a,l) binom(m_(a,l),2)=sum_(b<c) M(b,c) and W=sum_(b<c) M(b,c) log Q(b,c). In each fiber each prime has at most two target tags, so at least binom(m,2)-floor(m^2/4)>=binom(m,2)/2-m/4 equal-tag pairs. Summing over all primes, labels and pins, with sum_(a,l) m=n^2, gives W >= (T/2-n^2/4) log P. The bisector bound above gives W <= T(log(2R)-log(P)/2)+binom(n,2)log P (all unordered target pairs, including zeros). Subtract:
T*Delta <= (n^2/4+binom(n,2))*log P.
Cauchy-Schwarz over the K actual labels for each of n pins gives n^3/K <= n^2+2T. Substitute, cancel n^2 and rearrange. All steps count actual attained mixed edges, not admissible labels or upper-envelope spectra. No density, independent choices, or uniform tag quotas are required. The theorem is unchanged by swapping colors.

## Review and limitations
Checked the signs in the circle equation, the modular identity, p vs q distinction, uniqueness of bisector parameter by primitive Bezout, and the exponent ratio for odd and even M (M=2 has ratio 0). The pair bound for M=1 uses positive mixed distances; disjointness is essential for this shortcut. n=1 is included (bound weaker than 1). If P=1 or 2R>=P, the asserted quantitative obstruction is not available. Logarithmic margin smaller than 1/sqrt(log n) is not ruled out. This covers only rectangle primes with primitive mixed residues; it does not prove any unrestricted balanced lower bound, much less the root. No external review or historical novelty claim. Lean interfaces are separate elementary algebra, not this full theorem.
