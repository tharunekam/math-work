# Cubic Bose–Chowla saturation, robust deletion, and the exact carry barrier

Written mathematical proof, not a solution of Erdős 41. This attacks the algebraic construction route and the exact fourth-correlation obstruction from TwoScaleCorrelation.md. All modular results below concern a fixed cyclic group. The last section explicitly separates them from integer uniqueness.

## 1. Exact fourth-correlation support in a cubic Bose–Chowla model

Let q be an odd prime power, F=F_q, E=F_{q^3}, M=q^3-1, and let theta generate E over F. Fix a primitive element g of E and write B={log_g(theta+a):a in F} in G=Z/MZ. Let H=log_g(F^*) be the subgroup of multiples of q^2+q+1. In particular theta need not be the chosen primitive g.

For d in G define R(d) to count ordered pairs (s,t) of unordered two-term sums (repetition allowed) of B with s-t=d. The classical B3 argument is immediate: equal products of three monic linear factors evaluated at theta give a polynomial of degree at most two vanishing at theta, hence identical products and identical multisets. It implies B2 by padding and cancellation. Thus the pair-sum objects are unambiguously determined by their residues.

**Theorem.** If d is nonzero in H, R(d)=0. If d is outside H, then
    (q - 2 - 3 sqrt(q))/4 <= R(d) <= q.
Consequently for q>=13,
    2B-2B = (G minus H) union {0}.

Proof. Put lambda=g^d and V=span_F{1,theta}, W=theta^2+V. Two-sums correspond bijectively under exponentiation to evaluations of split monic quadratics, inside W. We count f(theta)=lambda h(theta), where f,h are split monic quadratics. If lambda in F^* minus {1}, comparison of the theta^2 coefficients gives 1=lambda, impossible. For lambda outside F, multiplication by lambda does not preserve V: otherwise V would be an F[lambda]=E submodule of E, impossible since dim_F V=2. Therefore V and lambda V are distinct planes in the three-dimensional E; their sum is E and intersection has dimension one. The affine intersection W cap lambda W is a nonempty affine line of exactly q elements.

Parameterize the corresponding unique monic quadratics as
    f_s(X)=X^2+(a+bs)X+(c+es),
    h_s(X)=X^2+(a'+b's)X+(c'+e's),     s in F.
Both direction vectors (b,e),(b',e') are nonzero. At least one of b,b' is nonzero: otherwise the direction equality b theta+e=lambda(b' theta+e') would force lambda in F. The two discriminants Delta_f(s)=(a+bs)^2-4(c+es) and Delta_h(s) likewise are nonconstant polynomials, either linear (if the corresponding b is zero) or quadratic with nonzero square leading coefficient. They have degrees at most two, and cannot both be linear.

Write chi for the quadratic character, extended by chi(0)=0. For either discriminant, sum_s chi(Delta(s)) >= -1: a nonconstant linear has sum zero; a quadratic with square leading coefficient has sum -1 if squarefree, or q-1 if a square. For completeness, after completing the square the squarefree case is sum chi(s^2-u)=-1 for u !=0, since (s-y)(s+y)=u has exactly q-1 solutions. For the product of the discriminants, if its monic normalization is a square, its degree is even, so both discriminants have degree two and their leading coefficients are squares. In that case its character sum is nonnegative. In every other case the multiplicative Weil bound gives absolute character sum at most 3 sqrt(q), since the product has degree at most four. This is the standard distinct-root bound (Lidl–Niederreiter, Finite Fields, 2nd ed., Theorem 5.41).

For a quadratic over an odd field the indicator of splitting, including double roots, is at least (1+chi(Delta))/2. Multiplication of the two nonnegative lower bounds and summation gives
    R(d) >= (q + sum chi(Delta_f) + sum chi(Delta_h) + sum chi(Delta_f Delta_h))/4
         >= (q-2-3 sqrt(q))/4.
The q affine-line points give the upper bound. For q>=13 the lower bound is positive. The zero shift is represented. This proves the theorem.

This argument is exact in the finite group, not an asymptotic approximation to its support. In particular the exceptional set is an explicit subgroup, not merely a set of O(q^2) bad shifts from a moment inequality.

## 2. Robust saturation under deletion

Let D=(B-B) minus {0}, and let S be B with t vertices removed. Put L=(q-2-3 sqrt(q))/4. Assume |S|>=4 and 2t<L, which permits deletion of almost q/8 vertices for large q.

For any d outside H union D, each representation of d by a pair-sum difference is uncancelled. Each vertex lies in at most one positive pair among its representations, and at most one negative pair. Indeed, if two positive pairs share u, cancel u from the equality of their four-term differences and apply B3 to the resulting triples. Writing the positive pairs u+v and u+v', the first representation's v is absent from its negative pair, so the triple identity forces v=v'. The negative pair then also agrees by B2. Reverse signs for the other role. This works in G, with repeated entries as well. Removing t vertices therefore destroys at most 2t representations. For every d outside H union D,
    R_S(d) >= L-2t > 0.

Fix x outside B. At most one b in B has x-b in H: B has at most one point in each H-coset, because theta+a=scalar*(theta+a') forces scalar=1 and a=a'. At most two b in B have x-b in D: a representation x=b+u-v is uncancelled since x outside B, and B3 implies the unordered positive pair and the negative vertex are uniquely determined by x (compare two such representations by moving their negative vertices to opposite sides). Hence at most two choices for the marked positive vertex b.

Choose b in S avoiding those at most three exceptions. By the previous paragraph x-b is in 2S-2S. Thus x is in 3S-2S. Conversely a member of B minus S cannot belong to 3S-2S, because its representation would violate B3 of B; every member of S trivially belongs. We have proved the exact identity
    3S-2S = G minus (B minus S).

**Robust modular maximality:** Every B3 subset of G containing S is contained in B. In particular B is inclusion-maximal, and B is the unique maximal B3 extension of any such S. This is a statement about inclusion, not maximum cardinality. The same statement holds after a translation or multiplication by a unit in G.

The 2026 survey "Sidon sets from Erdős and Turán to yesterday", DOI 10.1112/jlms.70702, remarks on the maximality question for generalized Bose constructions. The result here treats only cubic extensions in odd characteristic under the displayed bound; it is not a claim about every order, characteristic, or every finite B3 construction. A targeted literature search did not locate this exact robust cubic statement, but broader novelty is not certified.

## 3. Exact integer carry obligation

The modular maximality theorem does NOT establish maximality of the usual integer representatives. Suppose S has a choice of distinct integer representatives in [0,M), and let x in [0,M) have residue outside B. In fact the preceding proof gives at least
    (|S|-3)(L-2t)/3
different certificates consisting of an unordered positive triple and unordered negative pair from S, with the same external x on the other side. There are at least |S|-3 choices for b and at least L-2t surviving ordered pair-difference representations per choice; each resulting unordered positive triple has at most three choices for the marked b, so division by three suffices even with repetition.

For an integer B3 extension, every certificate must have an exact nonzero carry:
    a+b+c - (x+u+v) = k M,   k in {-2,-1,1,2}.
The interval restriction gives the bound on k; B3 excludes k=0 since x is outside S. Thus at least one of the four nonzero carry values occurs in at least one quarter of the displayed number of certificates. For a near-full cloud and t bounded by a sufficiently small fixed fraction of q, this is Omega(q^2) certificates per external residue. If lifts could be proved to force a zero carry, it would rule out extensions across scales. No such assertion is made: four nonzero carries can in principle absorb these modular collisions. The packed-counts construction already on the official desk deliberately uses extra low digits to prevent lifts, so the modular theorem is consistent with its positive-limsup construction.

This is a new restricted arithmetic obstruction, beyond the earlier digit-omission, continuum, Sidon and coherent-matching results. It does not prove that general critical-density B3 prefixes are near-full algebraic clouds, and it does not close the finite cubic-deadline problem. The open directions are an exact carry obstruction for these models and a structural theorem for arbitrary critical-density prefixes.

## 4. Reproducibility and source boundary

The exact checker verify_bose_saturation.js uses integer arithmetic in prime-field cubic quotients, checks all residues for 45 models (15 primes 3 through 53, three degree-three generators per field), and independently enumerates pair-sum differences and the five-term support. It reports 1,601,679 nonzero-shift checks and 3,112,218 external-residue coverage checks, including selected deletions within the proven bound. It also checks marked-vertex incidence in the smaller models. The script's finite checks do not prove the theorem for all prime powers. The proof above uses the classical quadratic-character Weil bound, which is not formalized here.

Sources:
* Classical construction: M. B. Nathanson, The Bose–Chowla argument for Sidon sets, J. Number Theory 238 (2022), 133–146, https://arxiv.org/abs/2104.12711.
* R. Lidl and H. Niederreiter, Finite Fields, 2nd ed. (1997), Theorem 5.41 (multiplicative character estimate).
* Survey: https://doi.org/10.1112/jlms.70702 (maximality remark; no broader novelty claim).
* Official desk snapshot generated 2026-12-05T02:05Z: https://lefttosolve.com/p/Erdos41.erdos_41/agent.txt. It includes the packed-counts algebraic upper-limsup construction and typical-scale concentration, but no robust cubic modular saturation proof.

Root remains open. No official solution submission.
