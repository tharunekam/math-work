# Eisenstein cyclic orbit coverage: sharp radial factor and exact physical test

Research only; not the unrestricted Erdos661 theorem. The unit hypothesis below is essential.

Let Q(x,y)=x^2-xy+y^2, the Euclidean squared norm on Z[omega] for omega=e^(2 pi i/3). For a split prime p congruent to 1 mod 3, evaluation at the two roots omega_+, omega_- gives the two oriented components z_+, z_-, and Q(z)=z_+ z_- mod p. More generally, let a rotation rho have order t and reductions rho_+,rho_- of exact order t, inverse to each other. The following lemma applies at every split prime with this property (t=3 or 6 in the Eisenstein lattice, t=4 in the Gaussian lattice at the usual odd split primes).

**Radial double-hit lemma.** Assume Q(a), Q(b) are nonzero modulo p. Then among the t values Q(a-rho^j b), p divides at most two. Indeed each of the two nonzero component ratios a_+/b_+, a_-/b_- can select at most one j. If two distinct indices j,k are selected, the two component ratios are rho_+^j and rho_-^k (interchange names if needed). Writing A=Q(a), B=Q(b), we get A/B=rho_+^(j-k), a nonidentity t-th root. Consequently p divides
S_t(A,B)=A^(t-1)+A^(t-2)B+...+B^(t-1).
This follows by the geometric sum identity and invertibility of A/B-1. Merely testing A^t=B^t is strictly weaker, because the identity ratio cannot yield two distinct hits.

**Multiple blocks.** Suppose a disjoint block has m primes, all satisfying the above unit and order hypotheses, and every one of the t orbit distances is divisible by some prime in that block. At least t-m primes must each hit two indices: with d double-hit primes, the union size is at most m+d. In particular m>=ceil(t/2). If m<t, the product of the smallest t-m primes in the block divides no particular norm necessarily, but is a lower bound for the product of the actual double-hit primes. Across disjoint blocks the latter product divides S_t(A,B). For |a|,|b|<=R it is at most t R^(2t-2), since every summand is nonnegative and <=R^(2t-2). Thus the product of the smallest t-m primes from each block is <=t R^(2t-2). No full CRT period or distribution assumption is involved. This is a necessary condition, not a scalar palette estimate or sufficient criterion.

For t=3 and m=2 the sharp factor is A^2+AB+B^2, and for t=6,m=3 all three primes divide S_6. Norm-zero residues must be treated separately; no assertion is made about them.

## Exact two-distance primitive example

A={(50,0),(0,50),(-50,-50)}, B={(-83,0),(0,-83),(83,83)}. The full 9 cross squared distances are 17689 three times and 5239 six times. 17689=7^2*19^2; 5239=13^2*31. They are coprime and each is covered by both blocks (7,13),(19,31). The sets are disjoint and noncollinear. Two distances are optimal for n=3 even without lattice/symmetry assumptions: if all distances were the same, the three B points would lie in the intersection of two distinct circles centered at two A points, which contains at most two points.

## Scope of search and independent review

For two choices of separated prime blocks, the experiment exhausts all disjoint pairs of nonzero C3 orbits in the disk Q<=105^2 with Q a unit modulo every chosen prime. A first enumerator uses sector representatives and the sharp radial filter; a second uses lexicographic orbit representatives from the entire bounding square and no radial filter. They use different distance formula implementations and common-neighbor enumeration methods. Both enumerate every pair and count complete coverage of the actual three orbit distances, every primitive spectrum and every two-orbit-per-color rectangle. A C3 orbit has three points, and each of the three relative distances is repeated three times among the nine full cross pairs. Rectangles are counted once up to exchanging colors. The explicit winning n=3 witness was independently recounted by BigInt across all nine point pairs.

Correctness of the sector representatives: the half-open wedge 0<=y<x, x>0 has angle 60 degrees in the Eisenstein embedding (its image lies between angles 0 and 60 degrees). Its negatives plus its 120-degree rotations cover all six half-open 60-degree sectors exactly once. The bound |x|,|y|<=2R/sqrt(3) follows by completing the square in Q. No points of norm zero or nonunit are part of this scope. The direct enumerator also checks that no true edge violates the sharper factor. The two methods agree on all invariant counts, not necessarily the selected lexicographic witness.

No 6+6 balanced complete-cover rectangles occur in these two finite unit scopes. This does not exclude larger disks, nonunit points, irregular masks or other blocks. The search radius and blocks are exploratory choices. These tests provide no asymptotic saving. Review is same-worker proof checking and independent arithmetic implementations, not a separate human review. No Lean compilation is claimed for the staged extension.
