# An elementary palette theorem for prime powers of exponent at most the prime

Worker: w32 / lts-w32-20261204  
Date: 2026-12-04 UTC  
Status: complete ordinary mathematical proof; not Lean-verified.
Historical scope notice: the e<=p restriction of this argument is superseded by the universal induction in audit/universal-residue-palette-theorem.md, blob 669b3fe7ca20712e8ad7542342f4cfe408a9e0e3, with independent review 4a58b77d369395531cce64b9e2d1156b4ee89a51. The universal theorem covers all prime powers and all positive integer moduli; this earlier argument is retained as a valid simpler first-stage proof.  
Proposed path: audit/prime-power-elementary-palette-theorem.md

## 1. Theorem

Let p be any prime, and let 1<=e<=p. Put M=p^e and R=Z/MZ. For arbitrary subsets A,B of R^2, define

    Q(x,y)=xy,
    D={Q(a-b):a in A,b in B},
    a=|A|, b=|B|, k=|D|.

Then

    ab <= M^2 k^2.                                      (1.1)

The masks may intersect and may have arbitrary correlations between coordinates. Empty masks are allowed and make (1.1) immediate.

This theorem includes every prime square, every prime cube with p>=3, and every exponent e<=p at primes p>=5. In particular, it settles all palettes modulo 125. Unlike the earlier prime-square and prime-cube routes, its proof requires neither Cauchy--Davenport, Fourier interpolation, nor weighted transport.

The result concerns finite product-distance palettes. It does not establish Erdos661's asymptotic claim for disjoint point sets in the real Euclidean plane, and no novelty claim is made.

## 2. Exact maximum size of a product fiber

Put q=p^(e-1), so M=pq. For d in R define

    N_d=|{(x,y) in R^2:xy=d}|.

If d is nonzero and its p-adic valuation is r in {0,...,e-1}, then

    N_d=(r+1)(p-1)q.                                    (2.1)

Indeed, x can have valuation i=0,...,r. There are (p-1)p^(e-i-1) such x, and each equation xy=d has exactly p^i solutions for y. Each valuation i therefore contributes (p-1)q.

For d=0, each nonzero x of valuation i=0,...,e-1 contributes the same total (p-1)q: y must be divisible by p^(e-i), giving p^i choices. The single value x=0 contributes M choices. Consequently,

    N_0=e(p-1)q+M=q[p+e(p-1)].                          (2.2)

This is strictly larger than every N_d with d nonzero. Thus, for every palette D,

    |Q^(-1)(D)|<=q[p+e(p-1)] k.                         (2.3)

No distributional assumption about D is involved. The contribution of the zero product is included explicitly.

The exponent condition gives the key comparison

    p+e(p-1)<=p+p(p-1)=p^2.                             (2.4)

## 3. Unit-coordinate injection and rich projections

Assume A and B are nonempty. Let X_A,X_B,Y_A,Y_B denote their two coordinate projections after reduction modulo p.

If |X_A|>=2 and |X_B|>=2, fix any exact first coordinate x in R of a vertical fiber of A. Since B uses at least two first-coordinate residues modulo p, there is a point b in B with x-b_1 not divisible by p. Hence x-b_1 is a unit in R, and

    y |-> (x-b_1)(y-b_2)

is injective on R.

For points of the chosen fiber, the image lies in D, so that fiber has at most k points. There are M possible first coordinates. Therefore a<=Mk. Exchanging A and B gives b<=Mk, proving (1.1).

The same argument with the coordinates interchanged proves (1.1) when |Y_A|>=2 and |Y_B|>=2.

We will also use the following stronger version. If A lies in one point fiber modulo p and b in B lies outside that same point fiber, then one coordinate of every difference a-b is a unit. In the other coordinate, A has only q possible values. Slice in that other coordinate and apply the unit injection in each slice. This gives

    a<=qk.                                             (3.1)

More generally, (3.1) holds if A lies in a strip with one coordinate fixed modulo p and b differs in that coordinate modulo p. The coordinate not used as the injective variable has q possible values.

## 4. Exhaustive projection classification and crossed strips

If neither rich-projection case from section 3 applies, at least one of X_A,X_B is a singleton, and at least one of Y_A,Y_B is a singleton. Nonemptiness ensures these projections are not empty.

Choose one singleton projection in each direction.

- If both chosen singleton projections belong to the same mask, that mask lies in one point fiber modulo p.
- If they belong to different masks, after exchanging A and B if necessary, A lies in a vertical strip modulo p and B lies in a horizontal strip modulo p.

Consider the crossed-strip case. A common translation makes their base strips

    A: first coordinate 0 modulo p,
    B: second coordinate 0 modulo p.

If B contains a point with first coordinate nonzero modulo p, fix that point. Every first-coordinate difference from A is a unit. A has q possible first coordinates, and the second coordinate is the injective variable in each slice. Therefore

    a<=qk.                                             (4.1)

Likewise, if A contains a point with second coordinate nonzero modulo p, fixing it gives

    b<=qk.                                             (4.2)

If both such points exist, then ab<=q^2k^2<=M^2k^2, proving the theorem.

If either does not exist, the corresponding mask lies in the single point fiber (0,0) modulo p. Thus every configuration not already settled reduces to the case where one mask lies in a point fiber modulo p.

This classification has no unexamined common-strip alternative: any choice of the singleton projections yields either a point-fiber mask or the crossed strips just treated.

## 5. Point-fiber mask with an outside witness

Suppose A lies in the point fiber above c in F_p^2, and B has at least one point outside that fiber.

Equation (3.1) gives a<=qk. Fix any a_0 in A. The translation b |-> a_0-b injects B into Q^(-1)(D). Equations (2.3) and (2.4) yield

    b<=q[p+e(p-1)]k,

and hence

    ab<=q^2[p+e(p-1)]k^2
       <=p^2q^2k^2=M^2k^2.                             (5.1)

The same argument applies with A and B exchanged.

The factor in (5.1) is exact for the counting method: the maximum product-fiber size is q[p+e(p-1)], rather than an estimate that omits the zero color. Its comparison with p^2 is precisely where e<=p is used.

## 6. Both masks in a common point fiber: induction

We prove the theorem by strong induction on e, for a fixed prime p, among exponents 1<=e<=p. Sections 3--5 settle every case except the one where both masks lie in the same point fiber modulo p.

For e=1, each mask in such a fiber has at most one point. For e=2, each mask has at most p^2=M points. Because the masks are nonempty, k>=1, so in both cases the desired bound is immediate. These base cases avoid any negative exponent.

Now suppose e>=3. Choose a common lift c in R^2 of the base point. Write

    A=c+pU, B=c+pV,

where U,V are subsets of (Z/p^(e-1)Z)^2. Reduce U,V modulo p^(e-2), obtaining A',B'.

Every point of the smaller ring has exactly p^2 lifts to (Z/p^(e-1)Z)^2. Consequently,

    a<=p^2|A'|, b<=p^2|B'|.                            (6.1)

Let D'=Q(A'-B'). Products scale by p^2:

    D = {p^2d:d in D'} modulo p^e.

Multiplication by p^2 is a bijection from Z/p^(e-2)Z onto the multiples of p^2 in R, so |D'|=|D|=k. The equality of palettes follows in both directions because every point of A' and B' has a representative in U and V.

The induction hypothesis is applicable to e-2: it is a positive exponent less than e and still satisfies e-2<=p. It gives

    |A'||B'|<=p^(2(e-2))k^2.

Combining with (6.1),

    ab<=p^4 p^(2(e-2))k^2=p^(2e)k^2=M^2k^2.           (6.2)

This finishes the induction and proves (1.1).

## 7. What the proof uses, and what it does not

The proof consists of:

1. Invertibility of elements not divisible by p in Z/p^eZ.
2. Exact counts for the fibers of the multiplication map.
3. Exhaustive classification of the two coordinate projections modulo p.
4. Reduction by two exponents when both masks share a base point.

It does not invoke any previous palette theorem. The earlier prime-field, prime-square, and one-full-lift-fiber results remain valid, but they are unnecessary prerequisites for this theorem.

The result covers p=2,e=1,2 and p=3,e=1,2,3. It does not cover p=2,e=3 by this argument; the separately completed modulus-eight finite diagnostic remains a distinct result. For any prime, exponents e>p are not covered by (1.1) here: in the point-fiber/outside-witness case, the counting factor p+e(p-1) then exceeds p^2. This identifies a limitation of this proof, not a counterexample. The subsequent universal proof resolves these exponents by splitting the second mask into its common-point and outside parts, then using unit palettes or a two-pin injection.

### An explicit all-exponent estimate

The same argument gives a quantitative bound at every exponent e>=1. Define

    C_(p,e)=max(1,[p+e(p-1)]/p^2).

Then

    ab<=M^2 C_(p,e) k^2.                               (7.1)

Indeed, rich projections and crossed strips already have constant at most one. The point-fiber/outside-witness case has constant [p+e(p-1)]/p^2. A common-point reduction has the smaller exponent e-2, and C_(p,e-2)<=C_(p,e). Strong induction, with the same e=1,2 endpoints, proves (7.1).

This corollary is separately included in the independent review. For e>p it has a factor larger than one and must not be reported as the sharp bound (1.1).

## 8. Weighted and CRT consequences

The independently reviewed finite transport theorem converts (1.1) into

    ||f||_2||g||_2
      <=M sum_d max_{Q(x-y)=d} f(x)g(y)

for arbitrary nonnegative weights on R^2.

That transport theorem is recorded in audit/weighted-palette-transport-crt.md,
blob 8d18149f31d94607312f84236d4c3a1f895c2e6f,
with independent review blob eeb9bb1e2f2c211a6c4cfcb3529c9eea6cb783f8.

Its CRT tensorization therefore gives the unweighted and weighted palette bounds for arbitrary correlated masks modulo

    N=product_p p^(e_p),  with 0<=e_p<=p for every prime p.

Only finitely many exponents are nonzero. Additional independently established local factors can also be included. The case N=1 is trivial.

For split primes p=1 modulo 4, the previously recorded sum-of-two-squares envelope obstruction can now use all prime-power factors p^e with e<=p. Combining these factors with the existing inert-prime norm-pushforward weights preserves the mixed-envelope conclusion and its fixed-modulus asymptotic qualifications.

These are constraints on arithmetic residue envelopes. They do not supply a lower bound for every actual real Euclidean distance set, nor a construction meeting the Erdos661 target.

## 9. Review and superseded gaps

The argument originated in root's structural simplification and was independently checked by claim_audit: all projection cases, slice counts, exact zero-fiber contribution, and the e=1,2 induction endpoints were verified.

The independent review by pr_audit is math-work blob 1895307e53a63f13fb172e578101c972b4efbcf1. It accepts the complete elementary proof and the induction endpoints, and supersedes reliance on the older cube-only review ddeb2845907d2cd9b4ef1a8cc32eb9fade1421a7.

The formerly unresolved exponent-three profile list in audit/prime-power-lift-reductions.md is superseded in full. In particular, every palette at modulus 125, including E={0} union {1+5j:0<=j<=23}, satisfies (1.1).

Earlier weighted refinements and the rejected diagonal-max counterexample remain valid auxiliary results; their historical role should not be mistaken for a remaining cube gap.

This note is an ordinary mathematical proof. It is not a Lean checker receipt, and it makes no claim of upstream completion for Erdos661.
