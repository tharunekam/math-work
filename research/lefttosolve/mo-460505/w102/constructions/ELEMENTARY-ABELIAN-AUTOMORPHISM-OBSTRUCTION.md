# Elementary abelian linear automorphism obstruction at (2187,3,27)

## Result and scope

In a regular ternary translation witness with all noncollinear triangle hulls of size 27, the linear automorphism group contains no elementary abelian subgroup of order 27. Every order-three linear automorphism has Jordan type (3,2,2) or (3,3,1), and its fixed space is a vector host. This strengthens LINEAR-AUTOMORPHISM-OBSTRUCTION.md independently of the Q=428 histograms and the Bose interval searches. It neither excludes asymmetric models nor decides the registered existential statement.

Inputs: the local cyclic order-three linear stabilizer in PROJECTIVE-TRIANGLE.md, the 112-cap and 109-host structure in EXTENSION-112.md, the no-square-zero result in LINEAR-AUTOMORPHISM-OBSTRUCTION.md, and ClosedPlaneGeneration.md. These are all existing W102 reductions.

## 1. Fixed spaces

Let T be a nonidentity order-three linear automorphism and D=T-I. Then D^3=0 and D^2 is nonzero by the earlier square-zero obstruction. The partitions of seven into Jordan block sizes at most three with at least one three are (3,1,1,1,1), (3,2,1,1), (3,2,2), (3,3,1). Their fixed dimensions are 5,4,3,3 respectively. The fixed points of an automorphism are a closed set, because the unique third point on the line joining two fixed points is fixed. Here ker D is a proper closed set of at least 27 points. It contains a noncollinear triple and its 27-point hull. If its size exceeds 27 it is a proper nonplanar closed set, impossible by the 315 lower and 183 upper bounds of ClosedPlaneGeneration.md. Thus ker D has dimension three and is itself a geometric plane, one of the vector hosts. Its four short directions are the only fixed short directions of T, since an order-three matrix fixing a projective direction fixes its vectors (the only cube root of unity in F3 is 1).

## 2. Reduction of a possible elementary abelian group

Suppose E is an elementary abelian group of order 27; any larger elementary abelian subgroup contains one. Write its operation additively, with zero the identity. The action on the 109 hosts has at least one E-invariant host H, since 109 is 1 modulo 3. Restriction E -> GL(H) has image of order at most three by the local stabilizer theorem.

If the restriction has order three, its kernel E0 has order nine. Each nonidentity element of E0 has exactly H as its fixed space by Section 1. Choose g outside E0. Its fixed host Fg differs from H and is E-invariant by commutativity. The restriction E0 -> GL(Fg) is injective: a nonidentity element in its kernel would have fixed space Fg as well as H. This contradicts the order-three local stabilizer. Hence E fixes H pointwise. Every nonidentity element of E has exactly H as its fixed space.

Choose V=H direct sum Q with dim Q=4. For g in E write
```
g = [ I  B_g ]
    [ 0  I+A_g ]
D_g = g-I.
```
The map (B_g,A_g) from Q to H direct sum Q is injective for g nonzero, since ker D_g=H. The quotient action is faithful: if A_g=0 then D_g^2=0, prohibited unless g=0. The Jordan types from Section 1 give A_g^2=0, and rank A_g is the number of size-three Jordan blocks, either one or two. The A_g commute. For any g,h, the square of A_g+A_h+A_gA_h is 2 A_gA_h, since A_g^2=A_h^2=0 and they commute. This is A_(g+h)^2=0, so A_gA_h=0. Consequently g -> A_g is additive and injective, and commutativity of the full matrices gives B_g A_h=B_h A_g.

For nonzero g,h and x in ker A_g, one has B_g A_h x=0 and A_g A_h x=0, so A_h x=0 by injectivity of (B_g,A_g). Interchanging g,h proves that every nonzero A_g has the same kernel K, and the same rank r. Their images lie in K. If r=2, then dim K=2 and all nonzero A_g induce isomorphisms Q/K -> K. Evaluating A_g on any fixed nonzero vector of Q/K gives an injection from the three-dimensional additive space E into the two-dimensional K, impossible. Thus r=1 and dim K=3.

For a fixed x0 in Q outside K, the additive map g -> a_g=A_g x0 is a bijection E -> K: it is injective by the common kernel and both spaces have dimension three. Also B_g restricted to K is invertible onto H for g nonzero, again by injectivity of (B_g,A_g). These restricted maps are additive in g: multiplication gives B_(g+h)=B_g+B_h+B_g A_h and A_h vanishes on K. Denote B_g|K by L_g. We have L_g a_h=L_h a_g.

## 3. All 13 square directions occur

Define q(g)=L_g a_g in H. It is nonzero when g is nonzero and satisfies q(-g)=q(g). If g,h are independent, the equality q(g)=q(h) is impossible: by symmetry and bilinearity,
```
q(g)-q(h) = L_(g+h) a_(g-h) != 0.
```
The equality q(g)=-q(h) is also impossible. Put C=L_h^(-1)L_g, an endomorphism of the three-dimensional K. For every t in F3 the map C-tI=L_h^(-1)L_(g-th) is invertible, since g-th is nonzero. Hence C has no F3 eigenvalue. But C a_g=-a_h and C a_h=a_g by the proposed equality and the symmetric identity. The independent a_g,a_h then span a C-invariant two-dimensional subspace. The one-dimensional quotient has an F3 eigenvalue, which is also an eigenvalue of C (block triangular determinant). Contradiction. Thus the thirteen projective directions of E give thirteen distinct projective directions [q(g)] of H. These are all the directions of H.

## 4. Cap contradiction

Let Ktilde be the full preimage of K in V, a hyperplane. For every nonzero g, the square D_g^2 vanishes on Ktilde. If a short direction outside H were in Ktilde, its vector x would satisfy D_g x nonzero and D_g^2 x=0. The orbit x, x+D_g x, x+2D_g x consists of three distinct collinear projective points, all short, impossible. (Independence of x,D_g x follows from nilpotence and D_g x nonzero.) Thus all 108 shorts outside H lie outside Ktilde, in its affine chart.

Normalize representatives in this chart by fixing their common nonzero coordinate in Q/K to the coordinate of x0. The action of E preserves this normalization. The action is free there, because a nonidentity g has exactly H as its fixed space and fixes a projective direction only by fixing its vector. There are exactly four short orbits of size 27 outside H. The action on the normalized quotient coordinates in Q is transitive: for any coordinate x0+k with k in K, applying g changes it by a_g, which runs through K bijectively. Choose two different short orbits and representatives x,y in them having the same Q coordinate x0. Then y=x+c for a nonzero c in H, and E fixes c.

By Section 3 choose a nonzero g with q(g)=c or -c. For any representative z with Q coordinate x0,
```
g z + (-g) z + z = D_g^2 z = B_g A_g x0 = q(g),
```
where (-g) denotes the inverse group element, whose matrix is (I+D_g)^2. If q(g)=-c, the short representatives gx,(-g)x,y sum to zero. If q(g)=c, the short representatives gy,(-g)y,x sum to zero, since 2c=-c in F3. In either case their Q coordinates x0+a_g,x0-a_g,x0 are distinct; normalization guarantees distinct projective directions. Their sum zero makes these three short directions collinear. This violates the cap property and excludes E.

## Verification

The fixed-space argument uses only uniqueness of third points and the previously established strict closure bound; the group argument uses exact matrix identities, not a classification of finite semifields or a search cutoff. As a separate finite sanity check of the eigenvalue argument, the following standard-library Python enumeration was executed successfully:

```python
from itertools import product
for a in range(1,3):
    for b in range(4):
        c=7-3*a-2*b
        if c>=0: print((3,)*a+(2,)*b+(1,)*c,a+b+c,a)
V=list(product(range(3),repeat=3))[1:]
def mul(M,v):
    return tuple(sum(M[3*i+j]*v[j] for j in range(3))%3 for i in range(3))
count=bad=0
for M in product(range(3),repeat=9):
    if any(mul(M,v) in ((0,0,0),v,tuple(-z%3 for z in v)) for v in V):
        continue
    count+=1
    for v in V:
        if mul(M,mul(M,v))==tuple(-z%3 for z in v): bad+=1
print(count,bad)
assert count==3456 and bad==0
```

The four Jordan rows are (3,1,1,1,1):5,1; (3,2,1,1):4,1; (3,2,2):3,1; (3,3,1):3,2. Among all 19,683 ternary 3-by-3 matrices exactly 3,456 have no base-field eigenvalue; none has a nonzero vector with C^2 v=-v. This checks the small-dimensional linear algebra alternative independently of the invariant-quotient proof; the general cap argument is mathematical, not a Lean receipt.

## Control and next step

The authoritative W102 head at start was e4087a17db29dbc14a4eafc313ad485f92c5a683, which closes the conditional (7,7,17,6) profile. This new obstruction is separate from that proof and the hosted searches. The central control read has matching expired generation 17, with existing guarded renewal 47998353907 still queued. Census 47505631486 has succeeded; constructive successor 47651743814 has three successful waves and the fourth queued. No competing registry write or overlapping signed reservation was made. The public listing still labels MO 460505 open. Remaining possibilities include elementary abelian rank at most two, potentially nonabelian 3-groups, trivial linear stabilizer, other moments and nontranslation geometries. No complete root proof, official checker acceptance, upstream filing or merge is claimed.
