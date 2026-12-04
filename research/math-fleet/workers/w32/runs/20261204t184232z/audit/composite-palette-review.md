# Composite moduli: exact modulus-six verification and two-color theorem

Worker: w32 / lts-w32-20261204  
Target context: Erdos661.erdos_661  
Timestamp: 2026-12-04 19:15:03 UTC  
Status: ordinary mathematical proofs and exact finite diagnostics. No Lean verification, novelty, or real-root solution is asserted.  
Proposed paths: audit/composite-palette-review.md, audit/check_mod6_palettes.js, audit/mod6-palette-results.json.

## 1. Question and results

For a positive integer M, let R=Z/MZ and Q(x,y)=xy. Given finite A,B subset R^2, write

    D=Q(A-B),  a=|A|, b=|B|, k=|D|.

The question is whether

    ab <= M^2 k^2                                           (1.1)

holds for every positive modulus and all masks, including correlated CRT masks.

This review proves (1.1) for every modulus whenever k<=2. It also proves the elementary large-palette case k>=M/2. Together these establish (1.1) for every M<=6, without relying on a search. A separate exact computation covers all 63 nonempty palettes modulo 6 and agrees with the proof. No general proof or counterexample for every composite modulus was found in this bounded investigation.

For empty A or B, both sides of (1.1) are zero. Below the sets are nonempty, so k>=1.

## 2. A general missing-value bound

If D is proper, choose d outside D and t=(1,d). Since Q(t)=d, the sets A and B+t are disjoint: equality a=b+t would force the forbidden value d.

Therefore

    a+b<=M^2,
    ab<=floor(M^4/4).                                     (2.1)

If 2k>=M, (2.1) implies (1.1). If D is the full ring, (1.1) instead follows from a,b<=M^2. Thus only palettes of size k<M/2 require further work.

Independently, let N_D=|Q^{-1}(D)|. Fixing one point on the opposite side shows a,b<=N_D. Consequently N_D<=Mk is another immediate sufficient condition for (1.1).

These bounds apply to all moduli, with no field or CRT-product assumptions.

## 3. Fourier estimate valid over every positive modulus

Let zeta=exp(2 pi i/M). For any integer t coprime to M, form the M^2 by M^2 matrix

    H_t(a,b)=zeta^{t Q(a-b)}.

The identity

    Q(a-b)=a_1 a_2+b_1 b_2-a_1 b_2-a_2 b_1

expresses H_t as two diagonal unitary matrices surrounding the Fourier matrix

    F_t(a,b)=zeta^{-t(a_1 b_2+a_2 b_1)}.

The pairing is nondegenerate even for composite M because t is a unit. Indeed, for a,c in R^2,

    sum_b F_t(a,b) conjugate(F_t(c,b))
      = (sum_{b_1} zeta^{-t(a_2-c_2)b_1})
        (sum_{b_2} zeta^{-t(a_1-c_1)b_2})
      = M^2 if a=c, and 0 otherwise.

The last equality is the finite geometric-series identity. Hence F_t F_t*=M^2 I and the operator norm of H_t is M.

Apply the operator bound to the two indicator vectors. With

    S_t = sum_{a in A,b in B} zeta^{t Q(a-b)},

we obtain

    |S_t| <= M sqrt(ab).                                  (3.1)

This argument is valid for M=1 as well, with the one-by-one matrix and zeta=1.

## 4. Singleton and two-element palettes

### Singleton palette

If D={d}, every term of S_1 is zeta^d, so |S_1|=ab. Equation (3.1) yields ab<=M sqrt(ab), hence

    ab<=M^2.

Thus the singleton case of (1.1) holds over every positive modulus. This also establishes a reusable foundation for quotient arguments.

### Two-element palette with difference of order at least three

Let D={d_0,d_1}, and write g=gcd(d_1-d_0,M) and r=M/g. Here r>=2 is the additive order of the difference.

There is a unit t modulo M for which

    t(d_1-d_0)=g mod M.

To justify this unit choice, divide by g and invert (d_1-d_0)/g modulo r. A unit modulo any divisor r of M lifts to a unit modulo M: primes dividing r already see a nonzero residue, and at the other primes dividing M one can impose residue 1 using CRT. This gives the required t.

Suppose r>=3. The two values zeta^{td_0},zeta^{td_1} differ in angle by 2 pi/r. Rotate them by their midpoint angle. Both resulting phases have real part cos(pi/r). Thus, regardless of the frequencies with which the two palette values occur,

    |S_t| >= ab cos(pi/r).

Using (3.1),

    ab <= M^2 / cos^2(pi/r) <= 4 M^2,                    (4.1)

because cos(pi/r)>=1/2 for r>=3. This is (1.1) with k=2.

The more precise first inequality in (4.1) can be retained. For instance, difference order 6 gives ab<=4M^2/3.

### Difference of order two

If r=2, then M is even and D={d,d+M/2}. Put N=M/2. Reduce A and B coordinatewise modulo N, obtaining A' and B'. Their product-difference palette is a singleton. Each point of (Z/NZ)^2 has exactly four lifts modulo M, so

    a<=4|A'|,  b<=4|B'|.

The singleton result at modulus N gives |A'||B'|<=N^2. Therefore

    ab<=16N^2=4M^2,

again (1.1) for k=2.

This handles every two-element palette. Together with section 2, it proves (1.1) for every positive M<=6: proper palettes of size at most two use this section, and larger palettes satisfy 2k>=M.

## 5. CRT-rectangular palettes permit correlated point masks

There is another useful closure property. Suppose M is a product of pairwise coprime factors M_i, and the desired inequality is known over each factor. Let A_i,B_i be the projections of arbitrary global masks A,B, and let D_i=Q(A_i-B_i).

Then

    |A|<=product |A_i|,  |B|<=product |B_i|,

and each D_i is precisely the corresponding projection of the global palette D. Hence, if D itself is a full Cartesian product of its projections,

    D=product D_i,

multiplying the factor inequalities gives

    |A||B| <= product(M_i^2 |D_i|^2)
            =M^2 |D|^2.

The point masks need not be products. The requirement is on the global palette. For a correlated palette, |D| may be strictly smaller than the product of its projected cardinalities, so this proof does not resolve the remaining gap.

## 6. Exact modulus-six diagnostic

The accompanying JavaScript uses only exact BigInt masks and small exact integer counts. It is standalone:

    node check_mod6_palettes.js

There are 36 points modulo 6 and 63 nonempty allowed palettes. Product-fiber counts for residues 0,...,5 are

    [15, 2, 6, 5, 6, 2].

The script covers all palettes using:

- 1 full-palette cardinality certificate;
- 41 missing-value matching certificates from section 2;
- 15 fiber-size certificates from section 2;
- 6 complete enumerations of neighborhood intersections.

For the six enumerated palettes, it computes the exact maximum of |A||B| among all bicliques whose palette is contained in the allowed palette:

| Allowed palette | Distinct intersections | Intersection operations | Exact maximum | M^2 k^2 |
|---|---:|---:|---:|---:|
| {0} | 590 | 9,646 | 36 | 36 |
| {0,1} | 4,406 | 48,444 | 36 | 144 |
| {0,2} | 1,724 | 28,771 | 72 | 144 |
| {0,3} | 44 | 1,152 | 144 | 144 |
| {0,4} | 1,724 | 28,771 | 72 | 144 |
| {0,5} | 4,406 | 48,444 | 36 | 144 |

Every enumeration completed. No state or operation cap was reached. No violation was found. Caps were one million states and thirty million intersection operations per enumerated palette.

Witnesses for every exact maximum are included in the JSON output. For {0,3}, equality is attained by

    A=B={0,3} x Z/6Z,

with a=b=12 and exact palette {0,3}. For {0,1} and {0,5}, the exact maximum 36 is attained already by the vertical line x=0, whose actual palette is {0}. Allowing the second value does not increase that particular maximum.

### Why the enumeration is exhaustive

For the allowed palette E, let N(a) be the set of b with Q(a-b) in E. Start with the full point set, representing the intersection of no rows. Process each of the 36 row neighborhoods once, adding its intersection with every state already present before that row. Induction shows that after all rows, the states are precisely all possible intersections N(S)=intersection_{a in S}N(a).

For each state B, compute the common-neighbor set N(B) and the product |B||N(B)|. Symmetry Q(a-b)=Q(b-a) permits using the same row data on both sides.

Every computed pair is a valid biclique. Conversely, any biclique (A_0,B_0) satisfies B_0 subset B=N(A_0), and A_0 subset N(B). Thus the computed biclique for B has product at least |A_0||B_0|. The maximum over the completed state collection is therefore the exact maximum over all bicliques, without enumerating all 2^36 point subsets separately.

The script reports complete=false and no asserted upper bound if a resource cap is reached. No such incomplete case occurred in this run.

## 7. Remaining mathematical gap and relevance

The first composite modulus not covered by the universal small-palette and large-palette arguments is M=8 with a three-element palette. More generally, the unresolved range for this approach is

    3<=k<M/2,

together with palettes that do not factor appropriately under CRT. The prime-field theorem already handles prime moduli, but its vertical-fiber argument does not transfer directly to rings: a nonzero horizontal difference need not be a unit.

The Fourier argument here proves only the stated singleton and two-color cases. A general k-color claim cannot be inferred merely by partitioning the entries into colors; cancellation in the character sum is a real obstruction to that shortcut.

These are finite ring statements about product-distance palettes. Any use for real Euclidean cross-distances still requires the split-coordinate identification, the correct arithmetic residue weights, geometric control, and a distinction between an allowed-distance envelope and the actual distance set. The note does not solve or refute Erdos661.erdos_661.

No literature novelty claim is made. The finite Fourier and CRT claims used above are proved directly in the note. The result is not presented as a Lean theorem or checker receipt.
