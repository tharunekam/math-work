# Exact first signed-orbit collision and three-norm formula

Generation 37, existing W9061569/W103 forbidden-order support; continuation of SIGNED-ORBIT-SWEEP.md and its classical polarity repair. This is a theorem about the specified repair model, not an obstruction to arbitrary regular C4-free graphs.

Let p = 1 mod 6 be prime, h=(p-1)/2, and z a nontrivial cube root in F_p. Write [x] for the least absolute nonzero residue. The triples {[x],[zx],[z²x]} partition 1,...,h; E(L) counts triples with exactly two members <= L.

## Exact positive norm representation and first collision

There are unique integers 1 <= a < b with p=a²+ab+b². Here is an elementary proof, not requiring unique factorization in the Eisenstein integers. Set n=floor(sqrt p). The (n+1)² pairs (i,j) with 0<=i,j<=n map into p residues by i-zj. Two distinct pairs collide. Their difference (x,y) is nonzero, |x|,|y|<=n and x=zy mod p. Thus M=x²+xy+y² is positive, divisible by p and <=3n²<3p. It is 0 or 1 mod 3, so cannot equal 2p; it equals p. If xy<=0, M<=max(x²,y²)<=n²<p, impossible. Hence x,y have the same nonzero sign. Taking absolute values and sorting gives a,b; equality a=b would imply p=3a². For uniqueness, any two such pairs have ratios in the two roots of X²+X+1 over F_p. Swap one pair if needed so their ratios agree; then p divides their cross determinant. All four coordinates are <sqrt p, so the absolute determinant is <p and hence zero. Positivity and equality of their norms imply the pairs agree after sorting.

The orbit containing a,b has third member [a+b], since a/b is z or z². In fact a+b<=h: writing s=a+b, p>=3s²/4, so for s>=4, p>=2s+1, and s=3 gives p=7. Thus it is the triple (a,b,a+b), contributing to E(L) for b<=L<a+b.

There are no two members <=L for L<b. Indeed if 1<=u<v<=L are in one orbit, then p divides u²+uv+v² or u²-uv+v². The latter is positive and <=v²<p; the former is positive and <3p, not 2p by reduction mod 3. Hence the former equals p, and uniqueness forces v=b, contradiction. Therefore the first nonzero E(L) is exactly L=b. In particular the universal sufficient matching capacity p-1-2L holds at every L<b, rather than merely 3L²<p. For p=7 mod 12, the equality criterion proved in SIGNED-ORBIT-SWEEP.md implies maximal deletion L+1 at those degrees and strict failure of that maximal budget at every b<=L<a+b.

## Exact triangular norm count, all lengths

For 0<=L<=h,
 E(L) = #{(u,v): 1<=u<v<=L, L<u+v<p-L, p divides u²+uv+v²}.
Proof: if exactly two orbit members u<v are <=L, the third is [u+v] or [u-v] by the relation 1+z+z²=0. The difference has absolute residue <=L, so only the sum is possible. This gives the stated plus norm and the strict two-sided inequality. Conversely a pair counted by the right side has ratio z or z², and its third orbit member [u+v] is >L, so gives one exactly-two orbit. Each such orbit has just one pair <=L, establishing bijectivity.

## Constant-size formula near full degree

Assume 3L²<7p. Then E(L) equals the number of pairs in the following explicit list satisfying v<=L and L<u+v<p-L:
 (a,b), (b-a,2a+b), (2a,2b).
Indeed a counted norm is a positive multiple jp<7p. Since it is 0 or 1 mod 3, j=2,5 are excluded. Since an even norm forces both coordinates even, j=6 is excluded (6p is not divisible by 4). For j=1 use uniqueness above. For j=3, u=v mod 3 and the transformation A=(v-u)/3, B=(2u+v)/3 is integral with 1<=A<B and norm p (expand, or use u=B-A,v=2A+B). Hence (A,B)=(a,b). For j=4 the coordinates are even and division by 2 reduces to norm p. Conversely these three pairs have norms p,3p,4p respectively and each contributes precisely under the two inequalities. This proves the formula even for small p where the sum may fold modulo p. It also provides an exact test of maximal deletion L+1 in the previous p=7 mod 12 surgery throughout this larger near-full-degree regime, including lengths beyond the first collision where E returns to zero. No claim of unrestricted graph-order nonexistence follows.

## Regression and status

The accompanying exact integer JS regression compares the formula to a disjoint signed-orbit sweep, independently computes the triangular norm count for small fields, and verifies the first threshold on every tested prime. The proof is elementary written mathematics; full graph-level Lean assembly and independent owner review remain outstanding. The preceding three SignedOrbitSweep auxiliary Lean declarations passed run 48793991725; this new number-theoretic argument has not been kernel checked. Preserve original construction and worker attribution. No upstream filing.
