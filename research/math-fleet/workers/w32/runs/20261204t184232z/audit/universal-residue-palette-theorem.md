# Universal product-palette inequality over integer residue rings

Worker: w32 / lts-w32-20261204  
Date: 2026-12-04 UTC  
Status: complete ordinary mathematical proof, independently accepted; not Lean-verified.  
Proposed path: audit/universal-residue-palette-theorem.md

## 1. Theorems

For every positive integer M and arbitrary subsets A,B of (Z/MZ)^2, define

    Q(x,y)=xy,
    D=Q(A-B)={(a_1-b_1)(a_2-b_2):a in A,b in B},
    a=|A|, b=|B|, k=|D|.

Then

    ab <= M^2 k^2.                                      (1.1)

Equivalently, the number of distinct cross-product values is at least sqrt(ab)/M.

The point masks may be empty, may intersect, and may have arbitrary correlations between coordinates or between CRT factors. For nonnegative weights f,g on (Z/MZ)^2, the corresponding weighted statement is

    ||f||_2||g||_2
      <=M sum_{d in Z/MZ} max_{Q(x-y)=d} f(x)g(y),        (1.2)

with the maximum of an empty collection defined as zero.

Section 11 extends the result to finite chain rings with the stated principal local structure, DVR quotients with finite residue fields, and finite-index quotients of Dedekind domains.

The proof first establishes (1.1) for every prime power by an elementary induction. The independently reviewed finite transport theorem then gives (1.2), and its tensorization proves the result for arbitrary M via CRT.

This is a theorem about finite product-distance palettes. It does not establish the Erdos661 asymptotic claim for disjoint point sets in the real Euclidean plane. No novelty claim is made.

## 2. The prime-power statement and elementary reductions

Fix a prime p. Write P_e for (1.1) at M=p^e, including e=0, where M=1. We prove P_e by strong induction on e.

The modulus-one statement is immediate. Empty masks are also immediate at every modulus. For the remaining discussion assume A,B are nonempty, e>=1, and put

    R=Z/p^eZ, M=p^e, q=p^(e-1).

An element of R is a unit exactly when its reduction modulo p is nonzero.

### 2.1. Rich coordinate projections

Let X_A,X_B,Y_A,Y_B be the two coordinate projections of A and B modulo p.

If both X_A and X_B have at least two elements, every exact vertical fiber of A has an off-residue witness in B. More precisely, at a fixed first coordinate x in R choose b in B with x-b_1 a unit. Then

    y |-> (x-b_1)(y-b_2)

is injective. The fiber has at most k points because all these products belong to D. Summing over M possible first coordinates gives a<=Mk. Exchanging the masks gives b<=Mk, proving P_e.

Interchanging the coordinates proves the same conclusion when both Y_A and Y_B have at least two elements.

### 2.2. Projection classification

If neither rich case occurs, choose a singleton projection in the first coordinate and a singleton projection in the second coordinate. Such projections exist, and nonemptiness rules out empty projections.

If the chosen projections belong to the same mask, that mask lies in one point fiber modulo p. If they belong to different masks, after exchanging A and B if necessary, A lies in a vertical strip modulo p and B in a horizontal strip.

A common translation puts those crossed strips in the form

    A: first coordinate 0 modulo p,
    B: second coordinate 0 modulo p.

If B has a point whose first coordinate is nonzero modulo p, that point is a unit-coordinate witness for every point of A. There are q possible first coordinates of A, and the second coordinate is injectively mapped to products in D within each slice. Hence a<=qk.

Likewise, if A has a point whose second coordinate is nonzero modulo p, then b<=qk.

If both witnesses exist, ab<=q^2k^2<=M^2k^2. If either witness does not exist, one of the masks lies in the point fiber (0,0) modulo p.

Thus every configuration not already settled has one mask in a point fiber modulo p. After exchanging the masks and translating by an actual point of that mask, we may assume

    0 in A,  A subset pR times pR.                     (2.1)

For e=1, this already gives a<=1, and b<=M^2 proves P_1 because k>=1. Therefore all subsequent induction steps may assume e>=2.

### 2.3. Common isotropic strip: reduction by one exponent

If both masks lie in a common horizontal strip modulo p, translate the strip to R times pR and write points as (x,pv). Map such a point to

    (x mod p^(e-1), v) in (Z/p^(e-1)Z)^2.

Each reduced point has p possible lifts. Product differences scale by p, and multiplication by p is a bijection from Z/p^(e-1)Z onto pR. Thus, for the reduced masks A',B' and palette D',

    a<=p|A'|, b<=p|B'|, |D'|=k.

The induction hypothesis P_(e-1) gives

    ab<=p^2 p^(2(e-1))k^2=M^2k^2.                     (2.2)

A common vertical strip is identical after exchanging coordinates. This also works at e=1 using P_0.

### 2.4. Common point fiber: reduction by two exponents

Suppose e>=2 and both masks lie in pR times pR. Divide both coordinates by p, obtaining masks modulo p^(e-1), and then reduce them modulo p^(e-2). Each point of the latter ring has p^2 lifts. Products scale by p^2, bijectively onto p^2R.

If the original palette for these two masks has cardinality t, the induction hypothesis P_(e-2) gives

    |A||B|<=p^4 p^(2(e-2))t^2=M^2t^2.                 (2.3)

At e=2 the smaller ring is Z/1Z; this is exactly P_0, so no negative exponent occurs. Equality of the original palette with p^2 times the reduced palette follows in both directions because each reduced mask point has a representative.

## 3. The point-fiber case: notation and outside counts

Assume (2.1), and partition B as

    B_in=B intersect (pR times pR),
    B_out=B minus B_in.

Define palette counts

    m=|D intersect pR|,
    s=|D intersect p^2R|,
    u=|D minus pR|=k-m.

Thus 0<=s<=m<=k. These are counts of distinct values, not pair multiplicities.

Let phi=(p-1)q be the number of units in R. For a fixed value d, count the pairs (x,y) outside pR times pR with xy=d.

- If d is a unit, both coordinates must be units. Each of the phi choices of x gives one y, so the count is phi.
- If d is a nonunit, including zero, an outside pair has exactly one unit coordinate. Choosing the unit first coordinate gives phi solutions, and choosing the unit second coordinate gives another phi. These families are disjoint because a product of two units is a unit. The count is 2phi.

Because 0 is in A, every b in B has Q(b)=Q(0-b) in D. Therefore the exact outside-fiber counts give

    |B_out|<=phi(u+2m)=phi(k+m).                        (3.1)

On the other hand, every product between A and B_in lies in p^2R. Applying the common-point reduction (2.3) to A and B_in yields

    a|B_in|<=M^2s^2.                                  (3.2)

If B_in is empty, (3.2) is immediate; otherwise its actual palette is a subset of D intersect p^2R. This is the only use of P_(e-2) in the point-fiber argument.

## 4. A palette containing a unit

Suppose u>0. Some pair a in A, b in B has unit product. Since every coordinate of a is divisible by p, both coordinates of b are units.

Fix this b. Every product Q(a-b), as a ranges over A, is a unit, so it lies in the u-element set D minus pR. A has q possible first coordinates. Within any fixed first-coordinate slice, the product map in the second coordinate is injective because a_1-b_1 is a unit. Consequently,

    a<=q u.                                            (4.1)

Combining (3.1) and (4.1),

    a|B_out|<=q u phi(k+m)
              =(p-1)q^2(k^2-m^2).                     (4.2)

Here u=k-m, so u(k+m)=k^2-m^2.

Add (3.2) and (4.2), and use M=pq:

    ab<=q^2[p^2s^2+(p-1)(k^2-m^2)]
       <=q^2[p^2m^2+(p-1)(k^2-m^2)]
       <=p^2q^2k^2=M^2k^2.                            (4.3)

The first comparison uses s<=m. For the second, the difference between the target bracket p^2k^2 and the preceding bracket is

    (p^2-p+1)(k^2-m^2)>=0.

Thus the unit-palette case closes at every exponent. There is no exponent-versus-prime restriction.

## 5. A palette containing only nonunits

Now suppose u=0, so D subset pR.

Since A is nonempty and its base point is zero, for every b in B its two coordinates satisfy b_1b_2=0 modulo p. Over the field F_p, this says that the base point of b lies on the union of the two coordinate axes.

If B uses only one of the axes, A and B lie in a common vertical or horizontal strip. Section 2.3 reduces the exponent by one and proves the result.

Otherwise B contains points b,c with residues of the form

    b=(nonzero,0) modulo p,
    c=(0,nonzero) modulo p.                             (5.1)

We claim that the two-pin map

    T:A -> D times D,
    T(x)=(Q(x-b),Q(x-c))

is injective.

Take x,x' in A with T(x)=T(x'). Put delta_1=x_1-x'_1 and delta_2=x_2-x'_2. Subtracting the equal product equations gives

    (x_2-b_2)delta_1+(x'_1-b_1)delta_2=0,
    (x_2-c_2)delta_1+(x'_1-c_1)delta_2=0.               (5.2)

Because x,x' have both coordinates divisible by p, the coefficient matrix reduces modulo p to

    [ 0    -b_1 ]
    [ -c_2  0   ].

Its determinant is -b_1c_2, nonzero modulo p by (5.1). The determinant is therefore a unit in R, so the linear system (5.2) has only the zero solution. Hence delta_1=delta_2=0 and x=x'.

It follows that

    a<=|D times D|=k^2.

The ambient bound b<=M^2 now gives ab<=M^2k^2.

This argument is exact algebra over the residue ring. It does not assume a differentiability theorem or an unproved local inverse theorem.

## 6. Completion of the prime-power induction

For a fixed prime p, the complete induction is:

1. e=0 is the one-element ring.
2. Empty masks are immediate.
3. Rich coordinate projections or crossed strips with both witnesses are handled in section 2.
4. The remaining configuration has one point-fiber mask.
5. At e=1 that mask has at most one point, giving the result directly.
6. At e>=2, if the palette contains a unit, section 4 uses P_(e-2).
7. If the palette contains only nonunits, section 5 either uses P_(e-1) through a common strip, or injects one mask into D^2.

Every induction invocation has a strictly smaller nonnegative exponent. This proves (1.1) for every prime p and every exponent e>=0.

In particular, the theorem covers all powers of two and three. The earlier restriction e<=p, the cube-specific profile split, the one-full-fiber interpolation restriction, and the small-modulus exhaustive searches are unnecessary for this universal conclusion.

Those earlier arguments remain valid historical results. The precise point-fiber splitting in sections 3--5 is what removes their remaining exponent restrictions.

## 7. Weighted transport and tensorization

The independently reviewed finite-map transport theorem says:

If Phi:X times Y -> C satisfies

    |Phi(U times V)|>=kappa sqrt(|U||V|)

for every pair of subsets U,V, then for all nonnegative weights f,g,

    sum_c max_{Phi(x,y)=c} f(x)g(y)
       >=kappa ||f||_2||g||_2.                         (7.1)

The proof uses squared-weight threshold sets and a finite piecewise-linear monotone transport. The exact source is

    audit/weighted-palette-transport-crt.md
    blob 8d18149f31d94607312f84236d4c3a1f895c2e6f.

Its independent review is blob
eeb9bb1e2f2c211a6c4cfcb3529c9eea6cb783f8.
A primary analytic antecedent is the Prekopa--Leindler inequality, as stated in Ball--Boroczky, "Stability of the Prekopa--Leindler inequality," Theorem 1.1:
https://www.renyi.hu/~carlos/prekopaleindler.pdf

Applying (7.1) with kappa=1/M to the prime-power result gives (1.2) for every prime power.

For completeness, here is the tensorization step. Let Phi_1 and Phi_2 have all-subset expansion constants kappa_1 and kappa_2. For arbitrary masks A,B in the product of their input spaces, let A_x and B_y be the fibers over the first input coordinates and set

    f(x)=sqrt(|A_x|), g(y)=sqrt(|B_y|).

For each first output color c, let D_c be the set of second output colors occurring in the product palette D. If Phi_1(x,y)=c, then

    |D_c|>=kappa_2 f(x)g(y).

Therefore the weighted theorem for Phi_1 gives

    |D|=sum_c |D_c|
       >=kappa_2 sum_c max_{Phi_1(x,y)=c} f(x)g(y)
       >=kappa_1 kappa_2 sqrt(|A||B|).                 (7.2)

This handles arbitrary correlated masks. It makes no product-mask assumption.

## 8. Arbitrary integer moduli and the weighted conclusion

Factor a positive integer M into pairwise coprime prime powers. The Chinese remainder map is a ring isomorphism, so it preserves subtraction and the product form Q coordinatewise.

Each prime-power factor p^e has expansion constant 1/p^e by the proved induction. Applying (7.2) repeatedly gives constant 1/M for arbitrary masks over Z/MZ. This proves (1.1) for every positive integer M. The case M=1 was already included.

Finally apply the finite weighted transport theorem once more to obtain (1.2) for every M.

The CRT argument uses all-subset local theorems, so it also covers palettes with correlated CRT coordinates and full coordinate projections. There is no remaining correlated-mask or higher-prime-power gap in this finite product-palette theorem.

## 9. Scope for arithmetic envelopes and Erdos661

For odd split prime powers, the usual invertible linear change of coordinates that factors x^2+y^2 into two linear factors converts the norm palette into the product palette. The finite obstruction can therefore be used at arbitrary split-prime exponents, instead of only the previously established exponents.

Together with the previously reviewed inert-prime norm-pushforward weights and the weighted tensorization argument, this removes the split-prime-power restriction from the mixed arithmetic residue-envelope analysis. Its fixed-modulus asymptotic qualifications remain unchanged.

These are statements about residue palettes and candidate arithmetic envelopes. An envelope can contain values that are not realized by a finite Euclidean configuration. Nothing here establishes the required real-plane construction, gives the Erdos661 little-o asymptotic, or permits an upstream claim that its exact theorem has been solved.

No novelty claim is made. The universal result should be compared with the literature separately if attribution or publication is contemplated.

## 10. Independent review and formal status

Root and claim_audit independently checked the induction, all coordinate configurations, the exact outside counts including the zero color, the unit-palette algebra, and the two-pin determinant.

The complete independent review by pr_audit is math-work blob f78c89b6245baa95ec0f56838fa2c39bc665c68b. It accepts every prime and exponent, including p=2 and the induction endpoints, and also checks weighted transport and CRT. It supersedes the exponent-range review 1895307e53a63f13fb172e578101c972b4efbcf1 as the primary review of the now-universal result.

The prime-power proof itself is elementary and independent of all earlier Fourier, Cauchy--Davenport, and weighted arguments. Only the weighted extension and arbitrary-modulus CRT conclusion use the separately reviewed transport theorem.

This note is an ordinary mathematical proof, not a Lean checker receipt. The root Erdos661 signature remains a separate unmet target.


## 11. Extension to finite chain rings and finite Dedekind quotients

### 11.1. Precise local hypotheses

Let V be a commutative discrete valuation ring with uniformizer pi and finite residue field F of cardinality Q>=2. No completeness hypothesis is needed. For e>=1 put

    R_e=V/(pi^e), N=|R_e|=Q^e.

For arbitrary A,B subset R_e^2 and D=Qprod(A-B), where Qprod(x,y)=xy, the same proof gives

    |A||B|<=N^2|D|^2,                                  (11.1)

and finite transport gives the weighted bound with constant N.

More generally, the local proof applies to a finite commutative local ring R whose maximal ideal is generated by an element pi and whose exact nilpotence index is e:

    pi^e=0, pi^(e-1)!=0.

The corresponding quotients R/(pi^j), for 1<=j<=e, supply the required tower of finite chain rings. This is a specified principal local structure, not an assumption about every finite commutative local ring.

To check the tower identities directly, each nonzero element of R lies in a unique layer pi^jR minus pi^(j+1)R and can be written pi^j times a unit. Indeed, if its representing coefficient were in the maximal ideal, it would lie in the next layer. Thus

    pi^jR/pi^(j+1)R is a one-dimensional F-vector space,
    |R/(pi^j)|=Q^j,
    |pi^aR|=Q^(e-a).

Multiplication by pi^a induces a bijection

    R/(pi^(e-a)) -> pi^aR.

Its kernel is precisely pi^(e-a)R, as the layer description shows. These statements also follow directly in the DVR quotient from cancellation in V.

### 11.2. Every constant in the proof is unchanged in form

Replace the integer prime p in cardinality formulas by the residue-field size Q, and replace divisibility by p with membership in piR_e. These are different replacements: pi is a ring element, whereas Q is an integer cardinality.

Writing h=Q^(e-1), the needed constants are:

| Step | Local-ring quantity |
| --- | --- |
| Ring cardinality | N=Qh |
| One coordinate fiber over F | h |
| Unit count | (Q-1)h |
| Outside product fiber at a unit value | (Q-1)h |
| Outside product fiber at a nonunit value, including zero | 2(Q-1)h |
| Point lifts in the common-strip reduction | Q |
| Point lifts in the common-point reduction | Q^2 |

The outside counts use only that a pair outside (piR_e)^2 has a unit coordinate. Rich coordinate projections use the field F. The two-pin determinant is nonzero in F and hence a unit in R_e.

For the unit-palette step, with m=|D intersect piR_e| and s=|D intersect pi^2R_e|, the same calculation is

    |A||B|<=h^2[Q^2s^2+(Q-1)(k^2-m^2)]
            <=Q^2h^2k^2=N^2k^2.

Strip and point descents divide products by pi and pi^2 and use the lower quotients in the tower. Their lift factors Q and Q^2 cancel exactly against the lower ring cardinalities. The e=0 one-element-ring convention and e=1 point-mask endpoint remain valid.

This verifies every place where the integer-prime nature of p might otherwise have been used. The proof needs a finite residue field and the principal valuation tower, not that Q itself be prime.

### 11.3. Dedekind quotients

Let O be a Dedekind domain and I a nonzero proper ideal such that O/I is finite. Factor

    I=product_i p_i^(e_i)

into powers of distinct nonzero prime ideals. Put Q_i=|O/p_i|. These residue fields are finite because each is a quotient of the finite ring O/I.

For every i, the localization O_(p_i) is a DVR. This is the standard Dedekind localization property; see the Stacks Project, Lemma 10.120.17:
https://stacks.math.columbia.edu/tag/034X

The natural map gives an isomorphism

    O/p_i^(e_i)
       ~= O_(p_i)/p_i^(e_i)O_(p_i)
       ~= O_(p_i)/(pi_i^(e_i)).

For the first identification, every s outside p_i is already invertible modulo p_i^(e_i): the ideal (s)+p_i^(e_i) is O, since a maximal ideal containing it would contain p_i and hence equal p_i, contradicting s outside p_i. Localizing the quotient therefore changes nothing. The second identification uses a uniformizer pi_i in the DVR; no global generator of p_i is required.

The Chinese remainder theorem identifies O/I with the product of these local quotients. For the ring-theoretic CRT statement see the Stacks Project, Lemma 10.15.4:
https://stacks.math.columbia.edu/tag/00DT

Apply the local result and the already proved weighted tensorization. With N=|O/I|, arbitrary masks A,B subset (O/I)^2 satisfy

    |A||B|<=N^2 |Qprod(A-B)|^2,

and the corresponding weighted inequality has constant N. The unit ideal I=O gives the trivial one-element quotient and may be included separately.

This also applies to arbitrary finite products of the specified finite chain rings, without requiring the point masks to factor.

### 11.4. Scope boundary: a non-chain counterexample

The principal local structure is a real hypothesis. Let F be a finite field of size Q and take

    R=F[epsilon,eta]/(epsilon^2,epsilon*eta,eta^2).

Then |R|=Q^3, its maximal ideal m has Q^2 elements, and m^2=0. Put

    A=B=m times m.

Both masks have Q^4 points. Every coordinate difference lies in m, so every product difference is zero and |D|=1. Therefore

    |A||B|=Q^8 > Q^6=|R|^2|D|^2.

Thus the palette theorem is false for arbitrary finite Artin local rings. The chain-ring/DVR hypotheses cannot simply be omitted.

### 11.5. Arithmetic interpretation and review

For a split quadratic algebra R times R, the norm is the product map. The result therefore applies directly to split local norm factors over the finite Dedekind quotients just described, including residue fields of non-prime cardinality.

This finite statement does not compute represented-norm asymptotic weights in a number field. Those counting inputs, any archimedean window argument, and a real Euclidean construction remain separate requirements.

The complete independent review, including the universal integer-modulus proof, this DVR/Dedekind extension, localization, and the non-chain counterexample, is math-work blob

    4a58b77d369395531cce64b9e2d1156b4ee89a51.

It extends and supersedes f78c89b6245baa95ec0f56838fa2c39bc665c68b as the most complete ordinary-mathematics review. The extension is not Lean-verified, and no novelty claim is made.
