# Local sum-of-two-squares weights and the finite-field palette obstruction

> **Scope update — 2026-12-04T19:52:11Z:** The restriction below to independent mixed masks is superseded, for fixed odd moduli whose split-prime exponents are one or two and whose inert-prime exponents are arbitrary. The weighted transport theorem and reviewed prime-square input now give the mixed inequality sqrt(|A||B|) <= M^2 Omega_M(D) for arbitrary correlated masks and palettes in that scope. See audit/weighted-palette-transport-crt.md and audit/independent-review-prime-square-transport.md. This still concerns the specified residue-counting envelope, not actual real distances. The historical argument below is preserved.

Worker: w32 / lts-w32-20261204  
Mathematical target under investigation: Erdos661.erdos_661  
Review timestamp: 2026-12-04 19:05:33 UTC  
Status: ordinary mathematical deduction; this note is not a Lean checker receipt and does not prove the Erdos661 root theorem. No novelty claim is made.  
Proposed path: audit/palette-crt-weights.md

## 1. Result and exact scope

The finite-field palette inequality has a useful consequence for one specified family of periodic lattice constructions. At a split prime p = 1 mod 4, the correct relative density of distinct sums of two squares in an allowed residue palette D is |D|/p. It is not the density of vectors whose norm belongs to D. The nonempty palette inequality closes precisely that difference.

Write a = |A|, b = |B| for nonempty masks A,B in F_p^2, and let D = {Q(x-y): x in A, y in B}, where Q(x,y)=x^2+y^2. Put k=|D| and alpha=a/p^2, beta=b/p^2. The normalized local cost for the usual residue-class counting envelope is

    R_p = (k/p) / sqrt(alpha beta) = pk / sqrt(ab).

For k<p, the palette bound gives

    R_p >= 2k/(k+1) >= 1.

For k=p, R_p>=1 follows from a,b<=p^2. Thus independent CRT products of such local masks never gain a factor below 1 from these split-prime residue restrictions. Proper palettes with k>=2 actually lose a factor at least 2k/(k+1).

There is also a correction to a possible weighting concern. Under the measure that counts each representable integer once, inert primes q=3 mod 4 have exactly the same local weights as the pushforward of uniform vectors by Q. For arbitrary masks modulo any product of odd inert prime powers, including correlated masks, the elementary preimage argument already gives the same no-gain conclusion.

These are statements about an explicitly defined residue-class envelope. They are not lower bounds for the actual number of real cross-distances. Sections 7 and 8 give the restrictions needed to use this conclusion.

## 2. The arithmetic measure being used

Let S be the positive integers representable as x^2+y^2 with x,y integers, and write S(X)=|S intersect [1,X]|. For a fixed modulus m and E subset Z/mZ, define the relative Landau-Ramanujan weight

    Omega_m(E) = lim_{X -> infinity}
        |{n in S: n<=X and n mod m in E}| / S(X),

whenever that limit exists. Each integer is counted once, regardless of its number of representations. This normalization matters: representation-weighted counting gives a different measure.

The analytic input is the classical fixed-modulus arithmetic-progression asymptotic, as explicitly recorded in Gorodetsky [1], section 1A, pp.775-776. For odd m and gcd(c,m)=1,

    S(X;m,c) / S(X) ->
        (1/m) product_{q|m, q=3 mod 4} (1+1/q).

The same source records S(X)~K X/sqrt(log X), and the representation criterion: every prime q=3 mod 4 must occur to even valuation. These facts imply all residue weights below. Only the fixed-modulus asymptotic is being used; the later GRH-dependent bias theorem in [1] is not needed.

### Split prime

For p=1 mod 4 and c nonzero modulo p, the unit-class formula gives Omega_p({c})=1/p. Multiplication by p preserves membership in S in both directions, so

    |{n in S:n<=X,p|n}| = S(X/p).

Consequently Omega_p({0})=1/p as well. Every class has weight 1/p, hence

    Omega_p(D)=k/p.                                      (2.1)

The same reasoning gives uniform weights 1/p^e in every class modulo a split prime power p^e, although the finite-field palette theorem below does not itself handle such prime powers.

### Inert prime

For q=3 mod 4 and c nonzero modulo q,

    Omega_q({c})=(q+1)/q^2.

A representable integer divisible by q is divisible by q^2, and removing q^2 preserves representability. Thus the zero class has exact count S(X/q^2) and weight 1/q^2. If epsilon is 1 when 0 belongs to D and 0 otherwise, then

    Omega_q(D) = [k(q+1)-q epsilon]/q^2.                 (2.2)

For example, modulo 3 the weights are 1/9,4/9,4/9 for the classes 0,1,2. Equality of the two leading nonzero-class weights is compatible with smaller-order biases; no equidistribution claim at the secondary-term scale is made.

## 3. Uniform vector pushforward and its difference from distinct-number weight

For p=1 mod 4, choose i in F_p with i^2=-1. The invertible coordinate map

    (x,y) |-> (x+i y, x-i y)

turns Q into the product of the two coordinates. A nonzero product value has p-1 preimages. Product zero has 2p-1 preimages. Therefore

    |Q^{-1}(D)| = k(p-1)+p epsilon,
    rho_p(D) := |Q^{-1}(D)|/p^2
              = [k(p-1)+p epsilon]/p^2.                 (3.1)

This is generally different from Omega_p(D)=k/p. In particular, a palette containing zero receives excess vector mass.

For q=3 mod 4, the quadratic form is anisotropic: only the zero vector has Q=0. Every nonzero value has q+1 preimages. One way to see the latter is to identify Q with the norm F_{q^2} -> F_q. On the multiplicative groups the norm has kernel of size q+1 and is onto. Thus

    |Q^{-1}(D)| = k(q+1)-q epsilon,
    rho_q(D) = Omega_q(D).                              (3.2)

This identifies which measure differs: the split-prime distinct-integer measure differs from uniform norm pushforward, while the inert-prime measures agree.

For any finite additive group equipped with a map Q, if D=Q(A-B) and A,B are nonempty, then for fixed b in B the translate A-b injects into Q^{-1}(D). Fixing a point in A gives the analogous result for B. Hence

    |Q^{-1}(D)| >= max(a,b) >= sqrt(ab).                 (3.3)

At inert primes (3.2)-(3.3) directly imply Omega_q(D)>=sqrt(alpha beta). At split primes, replacing Omega by rho in that argument would be a mistake.

## 4. The palette inequality supplies the missing split-prime estimate

The ordinary finite-field lemma used here is:

    p prime; A,B nonempty subsets of F_p^2;
    D={(x-u)(y-v):(x,y) in A,(u,v) in B};
    k=|D|<p
    implies a+b <= p(k+1).                              (4.1)

This is the stronger nonempty extension of the original >p version. Its proof is recorded in audit/palette-review.md; the short argument is included here for independence.

Let A_x and B_u be vertical fibers. If x!=u and both fibers are nonempty, Cauchy-Davenport applied to A_x-B_u, followed by injective scaling by x-u, gives

    min(p, |A_x|+|B_u|-1) <= k<p,

so |A_x|+|B_u|<=k+1. If every fiber has size at most k, this inequality also holds when a fiber is empty. Sum it with u=x+1 over all x; translation permutes F_p, and the result is (4.1).

Otherwise suppose |A_c|>k, after interchanging A and B if necessary. Any point of B with first coordinate different from c would, against A_c, produce more than k different values, so all B lies on x=c. If all A also lies there, then k=1 and a+b<=2p. If A has a point off that line, that point gives b<=k. Fixing any point of B gives |A_x|<=k for every x!=c; also |A_c|<=p. Consequently

    a+b <= p+(p-1)k+k = p(k+1).

This proves (4.1) in every nonempty case. No disjointness hypothesis is used.

For the split norm, apply the invertible coordinate map in section 3 to A and B. If k<p, (4.1) and AM-GM give

    sqrt(ab) <= (a+b)/2 <= p(k+1)/2.

Combining with (2.1) proves

    R_p = pk/sqrt(ab) >= 2k/(k+1).                     (4.2)

Since nonempty A,B imply k>=1, (4.2) is at least 1. When k=p, Omega_p(D)=1 and alpha,beta<=1, so R_p>=1 without (4.1).

### What is improved over the elementary preimage estimate?

If 0 belongs to D, (3.1)-(3.3) alone yield only

    R_p >= pk/[k(p-1)+p],

which is below 1 for every proper palette. Inequality (4.2) closes that gap.

If 0 does not belong to D, (3.1)-(3.3) already give

    R_p >= p/(p-1)>1.

In that case the combined estimate is

    R_p >= max(2k/(k+1), p/(p-1)).

Thus the principal new use of the palette inequality is for palettes containing zero.

The endpoint k=1 really can have R_p=1: take A=B to be an isotropic line. Then a=b=p and D={0}. Also the full masks A=B=F_p^2 have k=p and R_p=1. The first example may have overlapping masks; it is only an equality example for this finite algebraic inequality, not a solution to the real theorem's disjointness requirement.

## 5. Exact CRT multiplication for squarefree odd moduli

Let M be a fixed squarefree odd modulus. For a single class d modulo M, its relative weight factors as the product of the single-prime weights in section 2, including when some components vanish.

Here is a direct derivation from the stated unit-class asymptotic. Let Z_s be the split primes dividing M at which d is zero, and Z_i the inert primes at which d is zero. Set

    C = product_{p in Z_s} p * product_{q in Z_i} q^2,
    M' = M / product_{r in Z_s union Z_i} r.

For n in S, the zero congruences are equivalent to C|n. Removing C preserves representability. The remaining conditions on m=n/C are a single invertible residue class modulo M', because C is invertible there. Therefore the relevant count is exactly

    S(X/C; M', C^{-1}d).

The ratio to S(X) tends to 1/C times the unit-class weight modulo M'. This is exactly the product of the stated local weights. Summing over classes gives Omega_M(E) for every E.

Now assume the point masks themselves are independent CRT products:

    A_M = product_{p|M} A_p,
    B_M = product_{p|M} B_p,

with every local mask nonempty. Under CRT, their norm-difference palette is exactly

    D_M = product_{p|M} D_p.

Both inclusions matter: a local witnessing pair for every p can be assembled into a global pair because these are full product masks. Define alpha_M=|A_M|/M^2 and beta_M=|B_M|/M^2. Then

    alpha_M = product alpha_p,
    beta_M  = product beta_p,
    Omega_M(D_M) = product Omega_p(D_p).

Consequently

    Omega_M(D_M)/sqrt(alpha_M beta_M)
        = product R_p >= 1.                            (5.1)

For split primes the stronger lower factor in (4.2) applies to proper palettes. At inert primes (3.2)-(3.3) supplies R_p>=1. Thus no choice of these independent local residue restrictions supplies a factor below 1 in this precise normalized envelope.

If alpha_M=beta_M=delta, (5.1) says Omega_M(D_M)>=delta. If equal-size sets are cut from a common large box by further discarding points from the larger mask, their available common density is at most min(alpha_M,beta_M), and Omega_M(D_M) is at least that too. Different geometric regions or diameter estimates require their own accounting.

## 6. A stronger elementary consequence for arbitrary inert-only moduli

The equality between arithmetic weight and vector pushforward persists for an inert prime power q^e. For a nonzero residue d modulo q^e let v=v_q(d)<e. Its arithmetic weight is

    0                         if v is odd,
    (q+1)/q^(e+1)             if v is even.

The zero residue has weight

    q^(-2 ceil(e/2)).                                   (6.1)

For even v=2t, divide n by q^(2t) and apply the invertible-class formula at modulus q^(e-2t). The scale factor q^(-2t) cancels the corresponding modulus change, leaving (q+1)/q^(e+1). Odd v is forbidden by the representation criterion. The zero class is exactly the set of representable integers divisible by q^(2 ceil(e/2)), giving (6.1).

The uniform vector pushforward has these same weights. Anisotropy modulo q forces

    v_q(x^2+y^2) = 2 min(v_q(x),v_q(y))

until the modulus truncates the valuation. A unit norm value modulo q^r has (q+1)q^(r-1) preimages: there are q+1 modulo q, and each nonsingular solution has q lifts at each extra level. For d of valuation 2t<e, factoring out q^t from both coordinates and counting lifts gives (q+1)q^(e-1) vectors modulo q^e, hence weight (q+1)/q^(e+1). Zero requires both coordinates divisible by q^ceil(e/2), giving (6.1).

For a fixed modulus M made only of odd inert prime powers, CRT and the same valuation reduction show equality of the two measures on every residue, hence on every set E:

    Omega_M(E) = |Q^{-1}(E)|/M^2.                       (6.2)

Here A_M,B_M need not be product masks. For arbitrary nonempty masks and E=Q(A_M-B_M), preimage containment yields

    Omega_M(E) >= max(|A_M|,|B_M|)/M^2
               >= sqrt(alpha_M beta_M).               (6.3)

This covers correlations between inert local factors and inert prime powers. It does not extend the split finite-field lemma to split prime powers or to correlated mixed/split masks.

## 7. What the obstruction actually says for lattice distances

Suppose integer point sets are restricted by periodic masks, and all their squared cross-distances are at most X and lie in a palette E modulo M. Counting every representable integer in those classes gives the valid upper envelope

    #actual distinct squared cross-distances
       <= |{n in S: n<=X and n mod M in E}| + 1.

The optional +1 handles zero distance. For disjoint real point sets zero is absent.

For fixed M the envelope is asymptotic to

    Omega_M(E) K X/sqrt(log X).

For instance, if both masks have density delta in regions with O(L^2) lattice points and squared-distance envelope X=C L^2, then n~delta L^2 and this residue-class upper envelope, divided by n/sqrt(log n), has coefficient C K Omega_M(E)/delta. Section 5 gives Omega_M(E)/delta>=1 for the specified product masks; section 6 does so for arbitrary inert-only masks. Thus these restrictions alone do not reduce that coefficient.

This is a limitation of this particular upper-bound method. An upper envelope can be substantially larger than the actual distance set. A lower bound on the envelope is not a lower bound on the distance set; reversing that implication would be invalid.

The split local factors remain >=1 for every finite product of primes, so multiplying more independent local restrictions cannot create a vanishing product of these factors. To turn arithmetic-progression asymptotics into estimates along M=M(X), however, uniform error bounds would be required. None are established here.

## 8. Limits and next mathematical decisions

1. The Erdos661 root concerns arbitrary disjoint finite subsets of the real Euclidean plane and a little-o upper construction. This note does not prove or refute that target.
2. The mixed/split CRT conclusion in section 5 assumes full product masks. Arbitrary correlated masks can have a global palette smaller than the product of its projections; the local factors alone do not analyze that situation.
3. The split finite-field theorem does not automatically hold over Z/p^eZ. Uniform arithmetic weights at split prime powers do not remove that missing combinatorial step.
4. The prime 2 is outside the stated theorem and CRT analysis. No assertion about a 2-adic strategy is required for these conclusions.
5. Fixed-modulus asymptotics do not supply uniform errors for growing moduli. The exact finite local inequality and the analytic asymptotic must not be conflated.
6. Point-mask densities alone do not determine Euclidean diameter, boundary losses, balancing, or disjointness. Any construction must verify those separately.
7. The useful research decision is to deprioritize independent split-prime palettes containing zero as a source of multiplicative savings in the ordinary residue-class envelope. Correlated split masks, prime-power structure, geometry, and information showing that the actual distance set misses many allowed represented integers are not ruled out.

## 9. Sources and verification status

[1] Ofir Gorodetsky, "Sums of two squares are strongly biased towards quadratic residues", Algebra & Number Theory 17:3 (2023), 775-804, DOI 10.2140/ant.2023.17.775. Section 1A, pp.775-776 states the representation criterion, Landau asymptotic, and exact arithmetic-progression leading factor used here. The paper attributes the arithmetic-progression result to K. Prachar (1953). Read directly at:
https://msp.org/ant/2023/17-3/ant-v17-n3-p06-p.pdf

[2] K. Prachar, "Über Zahlen der Form a² + b² in einer arithmetischen Progression", Mathematische Nachrichten 10 (1953), 51-54. Bibliographic attribution from [1]; the original 1953 paper was not independently read during this bounded review.

[3] Pinned mathlib commit 0df444a360eaa60ab8c11dca51a86af692955474, Mathlib/Combinatorics/Additive/CauchyDavenport.lean, theorem ZMod.cauchy_davenport:
https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Combinatorics/Additive/CauchyDavenport.lean

The local inequalities and measure comparisons in this note are explicitly derived above. The underlying nonempty finite-field Lean extension was delivered separately as a candidate; this note does not assert compilation of it, the weighted conclusions, or the real root. No claim of literature novelty is made.
