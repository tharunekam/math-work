# Fixed-host kernel obstruction: the linear group has order dividing nine

Conditional W102 mathematics for MO 460505, independent of the reserved Bose construction searches. Assume the regular elementary-abelian translation model V=F3^7, line size 3 and uniform noncollinear triangle hull size 27. Inputs: ClosedPlaneGeneration.md, EXTENSION-112.md, PROJECTIVE-TRIANGLE.md and LINEAR-AUTOMORPHISM-OBSTRUCTION.md (5c6bf6e7a299f208ce8a14702c2de2edc3bdffdb). This is not a registered root proof or a Lean kernel result.

**Theorem.** The linear automorphism group G has order dividing nine, improving the preceding bound 3^7. Every element of order three has a vector host as its fixed space, and Jordan type (3,3,1) or (3,2,2). A G-invariant vector host H has elementary abelian pointwise stabilizer K of order at most nine. If |K|=9 then G=K, its nonidentity elements have type (3,3,1), and its quotient flag has the field multiplication form described below.

## 1. Fixed spaces and the kernel

The fixed points of a geometric automorphism form a closed set by uniqueness of the third point on each line. A proper closed set containing a noncollinear triple is its 27-point plane, by ClosedPlaneGeneration. Hence the fixed space of a nonidentity linear automorphism has dimension at most three. An order-three matrix in dimension seven has Jordan blocks of length at most three, hence fixed dimension at least three. Exactly three blocks remain, of sizes (3,3,1) or (3,2,2). Its fixed space is a vector host.

The previous theorem makes G a 3-group. Its action on 109 hosts has a fixed host H. Its restriction to H has order dividing three by the local classification. The kernel K fixes H pointwise; each nonidentity member has fixed space precisely H. On Q=V/H, the 3-group K fixes a nonzero vector q by orbit counting on 81 vectors including zero. For a lift x, the evaluation k -> kx-x is an injective homomorphism into the additive group H: K fixes H pointwise, and nonidentity elements cannot fix x outside H. Thus K is elementary abelian of rank r<=3.

Use additive notation for K, with its corresponding linear operator denoted by g. Write N_g=g-I and A_g for its induced operator on Q. Each N_g^3=0 and N_g^2 V is contained in H. Hence A_g^2=0. Since the operators commute, A_(g+h)=A_g+A_h+A_g A_h; squaring gives 0=2 A_g A_h. Therefore A_g A_h=0, A_(g+h)=A_g+A_h, and all A_g have image in W=Q^K. The quotient action is faithful, since A_g=0 would imply N_g^2=0, already excluded for nonidentity elements.

## 2. Free short fibers and bilinear maps

The cap S has 112 shorts, four in H. Any quotient projective point supporting an outside short [x] has free K-orbit. Otherwise a nonidentity g fixes the quotient point and acts on its line by eigenvalue 1 (order three). Then N_g x is nonzero in H, N_g^2 x=0, and the distinct shorts [x],[gx],[g^2x] are collinear, contradiction. Normalize representatives in one occupied fiber to the same nonzero quotient vector q; they form x+C with C an affine cap in H. Fiber sizes are constant on K-orbits.

For this lift x define B(g,h)=N_g N_h x. It lies in H because A_g A_h=0. The map B is symmetric bilinear: the automorphisms commute, and the extra term N_g N_g' in the expansion of N_(g+g') kills N_h x because N_g' N_h x lies in H. If g,h are nonzero, N_h x is outside H by quotient freeness, so B(g,h) is nonzero by ker N_g=H. The equality B(g,g)=B(h,h) implies B(g+h,g-h)=0 and hence h=+g or -g. There are exactly (3^r-1)/2 distinct nonzero diagonal values.

For g nonzero and any c1,c2,c3 in C, the three shorts represented by x+c1, g(x+c2), g^2(x+c3) project to distinct quotient points. Their sum is B(g,g)+c1+c2+c3 because I+g+g^2=N_g^2 in characteristic three. A zero sum would give three collinear shorts. Thus the diagonal values avoid -(C+C+C).

## 3. Exclude rank three and bound rank-two fibers

If r=3, PG(Q) has 40 points and each occupied orbit has size 27; there is exactly one occupied orbit, and 108 external shorts imply |C|=4. If C spans affine dimension three, normalize it to {0,e1,e2,e3}. Its triple sumset contains zero, 12 distinct signed differences and four distinct sums of three different elements, disjoint from the differences. Thus at least 17 vectors are forbidden, leaving at most 10 diagonal values instead of 13. If C spans affine dimension two, its differences realize all four directions of the parallel plane U: an omitted direction would give an injection of four points into three parallel lines. Since c-d=c+d+d, the triple sumset contains U. Translation does not affect a triple sumset in characteristic three. A nonzero linear functional l on H with kernel U would give a homogeneous quadratic form l(B(g,g)) on F3^3 nonzero on every nonzero g. This is impossible: diagonalize the symmetric form; a zero coefficient gives a zero, opposite nonzero coefficients give a zero on two coordinates, and three identical nonzero coefficients give zero at (1,1,1). Thus r<=2 and |G| divides 27.

For r=2, the four diagonal values for e1,e2,e1+e2,e1-e2 are distinct and sum to zero. No affine five-cap C in H has four distinct vectors summing to zero in the complement of its triple sumset. Indeed a five-cap cannot lie in an affine plane, since its ten pairs would occupy four directions with at most two pairs each. Normalize four affinely independent points to 0,e1,e2,e3. The fifth point has 23 possibilities, of which 17 pass the cap test. Twelve have triple sumset size 22 and five size 27. The 60 four-element subsets of the complements of size five contain no zero sum. The following exact standard-library verifier checks every case (independently replayed also using packed ternary vectors in JavaScript).

```python
from itertools import product, combinations, combinations_with_replacement
from collections import Counter
V=tuple(product(range(3),repeat=3)); Z=V[0]
def add(*xs): return tuple(sum(a)%3 for a in zip(*xs))
base=(Z,(1,0,0),(0,1,0),(0,0,1))
counts=Counter(); rejected=0; checked=0
for p in V:
    if p in base: continue
    C=base+(p,)
    if any(add(*t)==Z for t in combinations(C,3)):
        rejected+=1; continue
    sums={add(*t) for t in combinations_with_replacement(C,3)}
    comp=set(V)-sums
    for t in combinations(comp,4):
        checked+=1
        assert add(*t)!=Z,(C,t)
    counts[len(sums)]+=1
assert rejected==6 and counts=={22:12,27:5} and checked==60
print('PASS: 23 fifth points, 6 noncaps, 17 caps, 60 complement quadruples; no zero-sum quadruple')
```

Affine normalization preserves the triple sumset up to linear equivalence; negating it preserves zero-sum quadruples. Thus |C|<=4 by taking a five-subset if necessary. With 108 external shorts and nine quotient points per free orbit, at least three free orbits are occupied. Moreover dim W>=2 by injectivity of g->A_g q into W, and dim W<=3 by faithfulness. If dim W=3, all 27 points outside its thirteen projective points are occupied, with four shorts each. If dim W=2, at most four free orbits exist among 36 outside points. There are either three occupied orbits of fiber size four or four occupied orbits with positive sizes <=4 summing to twelve.

## 4. Exclude dim W=3 in the rank-two case

Suppose |K|=9, dim W=3. Normalize quotient vectors outside W by a functional taking value 1 on the affine chart. Choose a base lift x with quotient q and use g->A_g q to identify K with a plane U0 in W. Choose y lifting a vector of W outside U0. The three free orbit fibers have representatives x+t y+C_t for t=0,1,2. Each C_t is a four-cap in H. The local short directions in H can be normalized to (1,+/-1,+/-1); differences of C_t cannot lie in these directions, since the two outside shorts and that short direction would be collinear.

Set L(g)=N_g y. On lifts of W, N_g maps into H and is injective modulo H for g nonzero. Therefore L(g) lies outside B(g,K), and L is linear since product terms kill lifts of W. B is unchanged by replacing x by x+t y, so its diagonal values avoid all three negative triple sumsets C_t+C_t+C_t.

Take three shorts represented by x+c0, g(x+y+c1), g^2(x+2y+c2). Their quotient vectors lie in three distinct orbits and sum to zero. Their sum in V is B(g,g)-L(g)+c0+c1+c2 (expand g=I+N_g and g^2=I-N_g+N_g^2, using N_g^2 y=0). This holds also for the identity g. Thus E={B(g,g)-L(g):g in K} avoids -(C_0+C_1+C_2). Equality of two values of E would imply B(g-h,g+h)=L(g-h), impossible for g!=h. Consequently |E|=9 and |C_0+C_1+C_2|<=18.

The exact finite necessary-condition check has no survivors. [Exhaustive C++ verifier](verify-rank2-hyperplane.cpp) (commit 7d718325faadcb96237c70305636f81f6146efbb) generates all 40 translation classes of four-caps satisfying the local difference restriction, and all 1702 unordered triples of these classes with sumset size <=18. Parameterize B by a=B(e1,e1), b=B(e2,e2), c=B(e1,e2). For each of the four nonzero projective arguments g require B(g,e1),B(g,e2) independent. There are 13104 such B's. Of these 8928 admit individual fiber classes and small-sum triples. For L(e1)=l,L(e2)=m, require L(g) outside B(g,K) for each of the same four g's. There are 1,036,800 such extensions of the eligible B's. None of their sets E is contained in a translated complement of a negative triple sumset (27,247,104 exact containment tests). Translation representatives are complete because every cap can be translated to contain zero. Arbitrary independent translations of C_t change the cross-sumset by their total translation, while the individual triple sumsets are unchanged. Unordered triples suffice because these necessary tests are symmetric in the classes.

[Independent Python verifier](verify-rank2-hyperplane.py) (commit 415976bf1460714908a807c60c61fce24f23168f) uses explicit sets, tests nonzero evaluations on all 16 projective pairs rather than column spans, and reduces B by the 48 signed coordinate permutations of H preserving its short cap. It finds 246 orbits of size 48 and 54 of size 24, covering all 13104 B's, and independently verifies the same 8928 eligible B's and 1,036,800 weighted extensions. Zero survivors. These coordinate permutations transport all tested necessary conditions; no oriented-line symmetry is assumed.

Actual commands and outputs (both exit zero):

```
g++ -O3 -std=c++17 verify-rank2-hyperplane.cpp -o /tmp/w102-r2-cpp
/tmp/w102-r2-cpp
B=13104 B_with_C=8928 B_with_triples=8928 extensions=1036800 tested=27247104 survivors=0
python verify-rank2-hyperplane.py
translation_classes 40 small_sum_triples 1702
signed_coordinate_orbit_sizes {24: 54, 48: 246} weighted_B 13104
weighted_B_with_C 8928 weighted_B_with_triples 8928 weighted_extensions 1036800 survivors 0
```

Thus dim W=2 whenever |K|=9.

## 5. Field normal form in the remaining rank-two case

Put R=Q/W, also of dimension two. Each A_g vanishes on W and maps R into W. For a projective direction r in R, let A^r:K->W be g->A_g r. The nine quotient points above r are represented by r+w (w in W); all their K-orbits have size |im A^r|. An occupied orbit must have size nine, so A^r is invertible and gives precisely one such orbit over r. At least three r's have invertible A^r.

Choose independent r0,r1 with this property. Identify W with K by A^r0, and let P=A^r1 in these coordinates. For each g, N_g induces M_g:W->H on lifts of W, injective for nonzero g and linear in g because product terms kill lifts of W. B(g,h)=M_g h is the earlier symmetric bilinear map for a lift of r0. Commutativity gives M_g A_h r1=M_h A_g r1, so B(g,P h)=B(P g,h). If P had an eigenvector g!=0 with eigenvalue lambda in F3, then B(g,(P-lambda I)h)=0 for all h, and hence P=lambda I. Scalar P would make r1-lambda r0 a nonzero common fixed vector modulo W, contradicting dim W=2. Thus P has no eigenvalue in F3 and is nonscalar.

In a basis e1,e2 write P=[[p,q],[r,s]]. The self-adjoint relation gives q a+(s-p)c-r b=0 for the three B coefficients. Since P is nonscalar the relation is nontrivial. The image of B spans a plane U in H: dimension at most two by the relation, at least two by injectivity of B(g,.) for g nonzero. Pick e!=0 in K, identify U with K via B(e,.), and regard B as a symmetric bilinear product on K with unit e and no zero divisors. In dimension two it is a field: in basis e,t the rule t^2=alpha e+beta t identifies the multiplication with the associative quotient F3[X]/(X^2-beta X-alpha), a field F9 by absence of zero divisors. In field coordinates the self-adjoint relation with g=e gives P h=(P e)h, and P e is outside F3. Identifying R with F9 by r0=1, r1=P e, we get A_g r=g r. Each nonidentity element of K has quotient rank two, so has Jordan type (3,3,1) on V (the quotient by the fixed space shortens each Jordan block by one).

## 6. Final bound on G

K is normal in G. On Q the group G preserves W and acts by invertible linear maps U_s on W, V_s on R, and conjugation alpha_s on K. From s A_g s^-1=A_(alpha_s g) follows U_s(g r)=alpha_s(g) V_s(r). Set g=1 or r=1; the additive bijection f(x)=U_s(x)/U_s(1) satisfies f(1)=1, alpha_s(g)=alpha_s(1)f(g), V_s(r)=V_s(1)f(r), and f(g r)=f(g)f(r). Hence f is a field automorphism. The conjugation image of G on K lies in the semilinear multiplicative group of F9, of order 8*2=16. As G is a 3-group, that image is trivial. K is central, and G is abelian since G/K is cyclic.

If G>K, choose s outside K. Its order is at most nine since s^3 in K. If s has order nine, its unipotent Jordan form must have a block of length seven: otherwise (s^3-I)^2=(s-I)^6=0 with s^3 nonidentity, contrary to the earlier square-zero obstruction. A single block of length seven has cube of type (3,2,2). Its quotient modulo its fixed space H has rank one, contrary to the rank-two quotient action of every nonidentity K member. Thus s has order three. Its fixed space is a host H' distinct from H. As G is abelian, K preserves H'. Its restriction to H' is injective, since any nonidentity kernel element would fix both H' and H pointwise, whereas its entire fixed space is H. But the local linear group has order three and |K|=9. This is impossible. Therefore G=K when |K|=9.

For smaller K, |G|<=3|K|<=9 already. This proves the stated bound of nine, a factor 243 improvement from 3^7. Smaller linear groups, asymmetric models, nonlinear symmetries and unrestricted incidence geometries remain open. The exact registered theorem is not established.
