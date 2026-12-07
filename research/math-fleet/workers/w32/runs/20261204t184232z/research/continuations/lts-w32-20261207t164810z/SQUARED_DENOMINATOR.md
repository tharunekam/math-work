# Rational common-circle folds: squared-denominator collision obstruction

Research only, ordinary proof. New continuation lts-w32-20261207t164810z, exact-root operations generation 58. Input: 12368e39df61f141d1da21117d6f8a12a6370c10, previous ELLIPTIC_TRIPLE.md. This addresses high-denominator compact-height folds rather than the preceding far-height dispersion argument. It is not a root solution.

## Exact arithmetic obstruction

Let x_i be distinct positive integers and h_i>0 rational, with x_i^2+h_i^2=D independent of i. All reduced h_i have the same positive denominator q: the reduced denominator of D is q^2, since x_i is integral. Write h_i=a_i/q with gcd(a_i,q)=1. Heights are distinct because x_i are positive and distinct. Then q^2 divides a_i^2-a_j^2.

At the pin (0,0), the actual squared distances to (x_i,h_i+t) for integral t are S(i,t)=D+2a_i t/q+t^2. Take two equal values, with row shifts t,u. Put e=gcd(2,q), Q=q/e, c=2/e, and delta=t^2-u^2. Then c(a_i t-a_j u)=-Q delta. Multiply by c(a_i t+a_j u) and rearrange:
  delta [c^2 a_i^2 + c Q(a_i t+a_j u)] = c^2(a_j^2-a_i^2)u^2.
The bracket is coprime to Q, since c and a_i are coprime to Q. Its gcd with Q^2 is also 1. The RHS is divisible by Q^2. Consequently
  Q^2 | t^2-u^2.
The square on Q is essential: using only reduction modulo q loses a full factor. This holds with arbitrary q including even q. If t^2=u^2 and t!=0, equal values give a_i t=a_j u. Positivity rules out u=-t, so t=u and i=j. For a given value and given nonzero t^2, the sign of t is fixed by the sign of S-D-t^2, and the height is fixed as well. The zero shifts all give D; remove them before counting.

If 0<|t|<=R, all shifts in any nonzero-row distance fiber have t^2 in [1,R^2] in one residue class modulo Q^2, and at most one point per such square. Thus the actual full cross-palette K for any configuration containing the pin on one side and N distinct such shifted points on the other (with any masks of the columns or row shifts) satisfies
  K >= N/(1+floor(R^2/Q^2)).
In particular Q>R gives injectivity on all nonzero rows. No lower bound on physical heights or vertical dispersion is needed. The conclusion is on actual distances, not a modular upper envelope. Squaring distances does not change the cardinality since the distances are nonnegative.

## Consequence for balanced folded checkerboards

Use one central column x=0 with h=0 and m target columns on the common circle, r even, rows k=0,...,r-1, any alternating color phase in each column. The columns are distinct so disjoint, exactly n=(m+1)r/2 per color. Choose any central pin, set t=k-k_pin and R=r-1. Each target column contributes r/2 opposite points, at most one of which has t=0. For r>=4 and m>=1 this gives N>=m r/4>=n/4. Therefore a balanced little-o construction in this family would require
  (1+R^2/Q^2)/sqrt(log n) -> infinity,
or equivalently q=o(r/(log n)^(1/4)) (since q/Q is 1 or 2, R~r). This is only a necessary condition. The previous elliptic triple construction can have unbounded rational denominator at fixed physical height; it now has a linear pinned palette as soon as q>2r, independently of the far-height argument.

## Large prime-power refinement and divisor partition

For an odd prime p with p^v | Q and p^(2v)>2R, consider only shifts t coprime to p. If their distance agrees with another shifted point, Q^2 | t^2-u^2 implies p does not divide u. Both t-u and t+u cannot be divisible by p, as p would divide 2t. Hence p^(2v) divides one of the two factors. Both have absolute value <=2R, so one is zero. The preceding uniqueness argument applies. In a full alternating-row column, the excluded shifts divisible by odd p are at most ceil(r/(2p)) of r/2, plus the zero shift if present (count it just once); a positive proportion remains uniformly for large r. This rules out the family with a large odd prime-power factor even at q substantially smaller than r. Analogously, if p=2 and t odd, both factors are even and at least one has valuation exactly 1 unless one is zero; 2^(2v-1)>2R forces equality of squares. That refinement needs an odd-row subset of positive density.

For general odd Q and gcd(t,Q)=1, a genuine nontrivial row collision gives a factorization Q=Q1 Q2 with coprime Q1,Q2 and Q1^2|t-u, Q2^2|t+u. Thus both Q1,Q2<=sqrt(2R). If Q lacks a divisor in [Q/sqrt(2R),sqrt(2R)] there are no nontrivial collisions on unit rows. This is necessary, not sufficient for equal distances: satisfying the congruence or divisor partition does not ensure the linear equality in the actual heights. The row-collision budget does not by itself bound arbitrary configurations, arbitrary multiple circles, or nonintegral normalized horizontal coordinates.

## Genuine small sharpness example

q=3, x1=4, a1=1, x2=3, a2=8: D=145/9. Both are positive circle heights in lowest terms. t=10,u=8 give equal squared values (verify 3*100+2*10=3*64+16*8=320). Here t^2-u^2=36 is divisible by Q^2=9 but not Q^3=27. Both shifts are nonzero and the heights differ. Thus one cannot replace the square by a universal cube or mistake the divisibility condition for injectivity at all scales. This exact collision has both even row shifts, so occurs in a full alternating balanced checkerboard with appropriate phases and r>=12.

The staged Lean file verifies only algebraic identities and a conditional Bezout cancellation/uniqueness interface; it has not been compiled. The ordinary proof of coprimality above uses standard elementary integer divisibility. No official root checker has been run on these results.
