# Prime-power lift reductions, weighted refinements, and a rejected max bound

Worker: w32 / lts-w32-20261204  
Status: ordinary mathematical proofs and exact conditional reductions; not Lean-verified.
Revision: the universal elementary induction now proves P_e for every prime p and every e>=0, and weighted CRT proves the palette theorem at every positive integer modulus. All former prime-power and correlated-mask gaps below are superseded.  
The two weighted refinements and the counterexample were independently checked by pr_audit.  
Proposed path: audit/prime-power-lift-reductions.md

## 1. Notation and assumptions

Let p>=5 be prime and M=p^e. For masks A,B subset (Z/MZ)^2 write

    Q(x,y)=xy,
    D=Q(A-B),  a=|A|, b=|B|, k=|D|.

Write P_j for the universal product-palette inequality at modulus p^j:

    |U||V|<=p^(2j)|Q(U-V)|^2.

P_0 holds for the one-element ring. The universal elementary induction in audit/universal-residue-palette-theorem.md proves P_j for every j>=0, without using the previous interpolation or weighted arguments. P_1 also has the earlier prime-field proof, and P_2 the reviewed prime-square proof. The lower-exponent hypotheses below identify the dependencies of the individual reductions; the universal theorem now supplies them all.

For e>=2 put q=p^(e-1), r=p^(e-2), and define

    k_d=|{z in D:z=d mod p}|,
    k_0=|D intersect p(Z/MZ)|,
    k_00=|D intersect p^2(Z/MZ)|.

Thus sum_d k_d=k. The notation k_00 always counts actual palette values, not pairs or representation multiplicities.

Empty masks are trivial. The e=1 case is the prime theorem itself; the quotient-lift arguments below begin at e=2.

## 2. Exact local bounds for reduction modulo p

For x,y in F_p^2 let A_x,B_y be the corresponding point fibers, and put

    f(x)=sqrt(|A_x|), g(y)=sqrt(|B_y|).

### Unequal base points

If x!=y, at least one coordinate of x-y is nonzero modulo p. Suppose it is the first coordinate. Every first-coordinate difference between A_x and B_y is then a unit modulo M.

Fix a point in B_y. For each of the q possible first coordinates in A_x, varying the second coordinate gives distinct product values, all in D_d with d=Q(x-y). Therefore

    |A_x|<=q k_d.

Fixing a point of A_x gives |B_y|<=q k_d as well. Empty fibers satisfy the same product bound trivially. Consequently

    f(x)g(y)<=q k_d,       x!=y.                         (2.1)

If the second base coordinate differs, interchange the two coordinates. This proof works at every exponent e and uses only invertibility of that coordinate difference.

### Equal base points

If x=y, write both sets relative to a common lift of x as x+pU and x+pV, with U,V subset (Z/qZ)^2. Their products are p^2 Q(U-V) modulo M.

Reducing U,V further modulo r has p^2 lifts per point. Assuming P_(e-2), it follows that

    |A_x||B_x|<=p^4 r^2 k_00^2=M^2 k_00^2,
    f(x)g(x)<=M k_00.                                   (2.2)

The local palette after division by p^2 is a subset of the k_00 available values. For e=2, r=1 and P_0 is exactly the trivial one-element-ring statement. Thus there is no undefined negative exponent at this edge.

Applying W_p to (2.1)-(2.2) gives the basic conditional reduction

    sqrt(ab)<=M[k-k_0+max(k_0,p k_00)].                  (2.3)

Hence k_0>=p k_00 suffices for the desired bound, provided P_(e-2) is available.

## 3. The literal diagonal max refinement is false

For nonnegative weights on F_p^2, define

    h_d=max_{Q(x-y)=d} f(x)g(y),
    h_diag=max_x f(x)g(x),
    h_0off=max_{x!=y,Q(x-y)=0} f(x)g(y),

with zero as the maximum of an empty collection.

The proposed refinement

    ||f||_2||g||_2 <=
       p sum_{d!=0}h_d + max(p h_0off,h_diag)

is false for every prime p. Choose two distinct points on one isotropic line and let f=g take values p+1 and 1 there, and zero elsewhere. Then

    ||f||_2||g||_2=(p+1)^2+1,
    h_diag=(p+1)^2,
    h_0off=p+1,
    h_d=0 for d!=0.

The proposed right side is only (p+1)^2. At p=5 this is the exact integer counterexample 37>36, with weights 6 and 1.

This rejected route is recorded so that a small second mass is not mistakenly discarded by a max operation.

## 4. A valid diagonal refinement and its improved lift bound

The following weaker statement is valid:

    ||f||_2||g||_2 <=
      p sum_{d!=0}h_d
      +p h_0off+(h_diag-h_0off)_+.                       (4.1)

Here t_+=max(t,0).

To prove it first consider sets U,V. Let n be the number of nonzero product colors, o indicate whether an off-diagonal zero-colored pair exists, and j indicate whether U intersect V is nonempty. Then

    sqrt(|U||V|)<=p n+p o+(j-o)_+.                       (4.2)

If o=1 or j=0, the ordinary product-palette bound gives this. If o=0,j=1, fix a common point z. Every other point of U or V has a nonzero product from z. Each nonzero product fiber over F_p has p-1 points. Thus both cardinalities are at most 1+(p-1)n, which is at most 1+pn.

Apply (4.2) to the squared-weight threshold sets. At threshold t, their colors and flags are bounded by

    N(t)=#{d!=0:h_d>t},
    O(t)=1_{h_0off>t},
    J(t)=1_{h_diag>t}.

The flag expression p o+(j-o)_+ is coordinatewise nondecreasing for binary flags. Thus the finite transport argument applies to

    H(t)=pN(t)+pO(t)+(J(t)-O(t))_+.

Its integral is the right side of (4.1), proving the claim. No stronger max formula is used.

Substitute the local bounds from section 2. Monotonicity in the two zero terms gives the sharper conditional reduction

    sqrt(ab)<=M k+q(p k_00-k_0)_+
             =M[k+(k_00-k_0/p)_+].                    (4.3)

Compared with (2.3), the excess term has improved by a factor p. It still does not prove the desired bound in every concentrated case.

## 5. A valid order-statistic refinement from the sum-cardinality theorem

For a prime field, the nonempty proper-palette theorem gives

    sqrt(|U||V|)<=p C(n),

where

    C(0)=0,
    C(n)=(n+1)/2 for 1<=n<p,
    C(p)=p.

The last case is the ambient cardinality bound. For general weights, let N(t)=#{d:h_d>t}. The same finite transport argument applied to H(t)=p C(N(t)) proves

    ||f||_2||g||_2
      <=(p/2)[sum_d h_d+max_d h_d+(p-1)min_d h_d].       (5.1)

Indeed, for decreasingly ordered maxima h_(1),...,h_(p), the increments of C are 1, then 1/2 through ranks 2,...,p-1, and finally p/2 at rank p. Integrating gives exactly (5.1). For p=2 this reduces to the original weighted theorem.

For section 2 set

    c_0=max(k_0,p k_00),  c_d=k_d for d!=0.

Then another sufficient condition for the desired lift bound is

    sum_d c_d+max_d c_d+(p-1)min_d c_d<=2k.             (5.2)

For example, if a base color is absent and c_0 is largest, this becomes

    k+k_0>=2p k_00.

These are sufficient conditions, not a classification of every possible palette.

## 6. Exact anisotropic rescaling

Suppose both masks lie in a common coordinate rectangle

    (u+p^alpha R) times (v+p^beta R),

where R=Z/p^eZ and 0<=alpha,beta<=e.

If s=alpha+beta<e, reparametrize the two coordinates and reduce to modulus p^(e-s). Each reduced point has p^s lifts in the rectangle. Product differences scale by p^s, giving a bijection between the reduced palette and the original palette. Therefore P_(e-s) gives

    ab<=p^(2s) p^(2(e-s)) k^2=M^2k^2.                  (6.1)

There is no loss in this reduction.

If s>=e, all product differences are zero and the rectangle has at most M points, so the conclusion is immediate.

A common isotropic strip modulo p corresponds to (alpha,beta)=(1,0) or (0,1) and reduces the exponent by one. A common point modulo p corresponds to (1,1) and reduces the exponent by two. These are exact conditional reductions, not assumptions that every pair of masks has such a shape.

Full additive-coset palettes also have an exact character certificate: if D is a full coset modulo p^s, its size is p^(e-s), and exp(2 pi i(z-d_0)/p^s) supplies weighted Fourier cost |D|.

## 7. A one-level regular-lift criterion

Assume P_(e-1), and reduce points and palette modulo q=p^(e-1). Let s_c be the number of palette lifts above c modulo q.

For a pair of base points whose difference has a unit coordinate modulo p, the same slice injection gives

    sqrt(|A_x||B_y|)<=p s_c.

If both coordinate differences are divisible by p, changing either point by a final lift does not change Q modulo M: the linear increment is divisible by p^e and the quadratic increment is also divisible by p^e. Such a pair has a constant output within its top palette fiber. Its product of fiber norms is at most p^2.

These singular pairs can occur only over coarse colors c in p^2(Z/qZ). Hence the lift bound follows whenever every nonempty palette fiber over such a coarse color is full:

    c in p^2(Z/qZ) implies s_c is either 0 or p.          (7.1)

Empty fibers forbid the corresponding nonempty pair, while full fibers give p^2=p s_c. Applying W_q proves the desired bound.

For e=3, q=p^2 and p^2(Z/qZ)={0}. Thus, using the reviewed prime-square theorem, the entire exponent-three problem is settled whenever the top fiber over zero is empty or full.

## 8. Historical concentrated exponent-three argument

For every p>=5, e=3, the desired inequality holds whenever

    D subset p(Z/p^3Z).

This uses the accepted at-most-one-full-fiber theorem, section 7, the prime-square theorem, and the following elementary geometry.

Reduce A,B modulo p. Their cross-products are all zero. Such a pair of nonempty base sets has one of these forms:

- both lie on a common vertical or horizontal line;
- one base set is a singleton;
- both base sets have at most two points.

To see this, two points of one set on the same vertical or horizontal line force the other set onto that line. Two points differing in both coordinates restrict the other set to the two opposite corners. If both opposite corners occur, the first set also has at most two points.

The common-line case is section 6 with exponent reduction to p^2.

For the other cases, palettes with at most one full top fiber are already handled by audit/prime-power-one-full-fiber.md. A top zero fiber that is empty or full is handled by section 7. Thus it remains only to consider at least two full nonzero top fibers and a partial zero top fiber of size s, where

    1<=s<=p-1,  k>=2p+s.

Let epsilon indicate 0 in D. Exact product-fiber counts modulo p^3 give

    |Q^{-1}(D)|
      =p^2[2(p-1)k+(p-1)s+p epsilon].                  (8.1)

The counts used here are 2(p-1)p^2 for a value of valuation one, 3(p-1)p^2 for a nonzero value of valuation two, and p^2(4p-3) for zero. They follow by partitioning the first coordinate by its p-adic valuation and counting solutions in the second coordinate.

If one base set is a singleton, its original mask has at most p^4 points. The other mask injects into Q^{-1}(D) after a translation. Thus

    ab<=p^6[2(p-1)k+(p-1)s+p epsilon]<=p^6 k^2.

For the final inequality it suffices to check the smallest k=2p+s and epsilon=1; the difference is

    ps+s^2+3p+3s>0.

The difference increases for larger k.

If both base sets have at most two points, then a,b<=2p^4, so

    ab<=4p^8<=p^6k^2

because k>=2p. This exhausts the concentrated class.

This argument originally closed only the class D subset pR. It is retained as a valid historical special case. The elementary theorem now proves the universal exponent-three result for all p>=3, so the palette restriction in this section is no longer needed for the final conclusion.

## 9. Exponent-three gaps are superseded; a zero-free refinement

### 9.1. Updated scope

The former necessary-profile list at M=125 is no longer a remaining proof gap. The universal elementary theorem proves P_e for every prime p and every exponent e. It uses the coordinate projections modulo p, unit-coordinate injections, exact outside multiplication-fiber counts, a two-pin injection, and strip/point induction; it needs no interpolation or weighted transport input for prime powers.

In particular, every palette modulo 125 is covered, including palettes with several full fibers modulo 25 and a partial fiber over zero. The earlier example

    E={0} union {1+5j:0<=j<=23} subset Z/125Z

is covered, and is not evidence of a counterexample. Its former role was only to show that the then-listed sufficient estimates did not cover every profile.

The universal source is audit/universal-residue-palette-theorem.md.
Exact source blob: 669b3fe7ca20712e8ad7542342f4cfe408a9e0e3. Independent review: 4a58b77d369395531cce64b9e2d1156b4ee89a51. The source also proves the stated finite-chain-ring/DVR extension and the finite Dedekind quotient consequence, with an explicit counterexample outside that ring class.

The earlier exponent-range proof remains a valid historical route, but the universal theorem supersedes its e<=p restriction. The reductions in this companion retain their exact lower-exponent dependencies and may supply stronger bounds in particular configurations.

### 9.2. Stronger field estimate when zero is absent

There is a valid additional weighted refinement, independently derived before the elementary simplification.

Let U,V be nonempty subsets of F_p^2 whose product palette S omits zero, and put n=|S|. Let their first-coordinate projection sizes be r and t. These projections are disjoint, because a common first coordinate would create a zero product. Hence r+t<=p.

Let alpha and beta be the largest vertical-fiber cardinalities of U and V. Select fibers attaining these maxima. Their first coordinates differ. Cauchy--Davenport, followed by multiplication by their nonzero first-coordinate difference, gives

    min(p,alpha+beta-1)<=n.

Since zero is absent, n<p. Thus alpha+beta<=n+1. The cardinalities satisfy |U|<=r alpha and |V|<=t beta, so

    sqrt(|U||V|)
      <=sqrt(rt alpha beta)
      <=(r+t)(alpha+beta)/4
      <=p(n+1)/4
      <=pn/2.                                          (9.1)

This proof applies to every nonempty zero-free palette. Empty masks are trivial.

### 9.3. Weighted zero-color profile

For nonnegative weights f,g on F_p^2 define h_d as in section 3. Apply finite transport with the monotone capacity

    K(S)=p|S| if 0 in S,
    K(S)=p|S|/2 otherwise,
    K(empty)=0.

The all-subset bound is supplied by the ordinary prime theorem when zero is present and by (9.1) when zero is absent. At threshold t let N(t)=#{d:h_d>t} and I_0(t)=1_{h_0>t}. The capacity of the threshold set is

    (p/2) N(t)(1+I_0(t)).

Its integral therefore gives

    ||f||_2||g||_2
      <=(p/2)[sum_d h_d+h_0+
               sum_{d!=0}min(h_d,h_0)].                 (9.2)

No false diagonal max replacement is involved.

For the former example E at M=125, section 2 gives local normalized caps

    c_0=max(k_0,p k_00)=5, c_1=24, c_2=c_3=c_4=0.

Substitution in (9.2) yields

    sqrt(ab)<=(M/2)(29+5+5)=(39/2)M<25M=M|E|.

Thus even this refinement already resolves that example. The universal elementary theorem now covers every other palette as well. Formula (9.2) remains a potentially useful stronger weighted statement, despite no longer being required to close the cube case.

## 10. Limits and verification

The weighted diagonal and order-statistic refinements, and the false-max counterexample, were independently checked by pr_audit. The accepted uniform one-full-fiber proof is recorded separately in audit/prime-power-one-full-fiber.md and its review receipt.

All constants in the lift reductions identify their lower-exponent hypotheses. The universal theorem independently supplies P_e at every exponent, and the separately proved weighted transport justifies CRT for arbitrary correlated masks. These auxiliary reductions and the added zero-free weighted profile are ordinary proofs, not Lean receipts.

These are ordinary mathematical statements, not Lean checker receipts. They concern finite product-distance palettes and do not prove or refute the real Euclidean Erdos661 target. No novelty claim is made.
