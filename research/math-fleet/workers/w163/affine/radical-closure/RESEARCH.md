# Radical closure and the sharp maximum compatibility-size threshold

Research handoff to W163, generation 16. Base 2f114fe9f3e7347cc543173ae83a12a260169ced. This concerns the random quadratic direction-plane model, not the complete Erdős 161(i) problem. It uses the earlier dependency-code and kernel-shadow results, including the earlier matching lower threshold for compatible flats. No novelty or upstream-credit claim.

## 1. Unique maximal compatibility extension in a fixed affine span

Fix an affinely independent compatible basis of an r-dimensional affine space U, written 0,e_1,...,e_r. Let H=exterior^2 U, M=binom(r,2), and p(x)=sum_{i<j} x_i x_j E_ij. Use F and K from dependency-code/RESEARCH.md. Let B denote the polar form of the fixed normalized quadratic plane labeling. Since the basis is compatible, B as a linear functional on exterior^2 H vanishes on the pure basis parity rows and descends to their quotient W0. Define the alternating bilinear form

    A(u,v) = B(F(u,v))

using the descended functional. The basis parity constraints vanish, and the one-extra expansion says the additional anchored parity of 0,e_i,e_j,x is exactly A(E_ij,p(x)). Consequently

    C = { x in U : p(x) in rad A }

is the unique inclusion-maximal compatible subset of U containing the given basis. Indeed, any compatible superset of the basis must satisfy all one-extra equations, hence is a subset of C. Conversely all one-extra equations on C vanish by the radical condition, and the mixed-row identity in dependency-code/RESEARCH.md gives all remaining parity equations, hence C itself is compatible. Every compatible set with this basis has the same closure C. This is stronger than merely preserving rank on adding points in the old pair-incidence span: all individually permitted extensions of a compatible basis may be made simultaneously, with no mixed conflicts.

The set C is the common zero locus of M-dim(rad A) homogeneous squarefree quadratic equations, chosen as a basis of the row space of A. The affine basis automatically belongs to C. In particular full pair-incidence dimension h=M forces the entire affine span to be compatible; an inclusion-maximal compatible subset in the full ambient space is a quadratic variety in its own affine span. The description is independent of the choice of affine basis *within a fixed compatible subset*: both resulting sets are maximal relative to their own chosen basis, and the following inclusion argument establishes equality when they span the same U. If C1 contains the original compatible subset X and C2 is the closure of another basis in X, then C1 contains that second basis and is compatible, so C1 subset C2. Symmetrically C2 contains the first basis, so C2 subset C1. No uniqueness across arbitrary disjoint compatible bases is asserted.

Moreover C is closed under completion of affine 3-cubes: if seven corners of an affine 3-flat in U belong to C, the eighth does also. Every squarefree polynomial of degree at most two has zero sum over a Boolean 3-cube (compose with the affine parametrization, expand, each monomial omits at least one cube variable). Thus the sum of the eight p vectors is zero; seven in the radical imply the eighth is in the radical. The same argument proves this for any compatible set after taking closure. A deterministic monotone extension algorithm now needs only compute A and test p(x) in its radical, not maintain a list of mixed tetrahedron constraints. If x lies outside U, a new affine basis is required; this algorithm does not address that step.

## 2. Fixed-basis random extension distribution

For a fixed r-simplex, condition on its compatibility in a uniform random quadratic Plucker template. The earlier exact rank formula and one-extra theorem give, for every point x outside the basis in U,

    Pr(x in C | basis compatible) = q = 2^(-(M-1)).

For two distinct such points x,y, the two-extra theorem gives

    Pr(x,y in C | basis compatible) = 2^(1+I(x,y)) q^2 <= 4 q^2,

where I is 1 precisely when all three nonzero affine dependencies have size four. These are exact conditional probabilities, since the pure simplex parity rank C(r,3) cancels. Let L0=2^r-r-1, Z=|C minus basis|, and mu=L0 q. Then E Z=mu, E binom(Z,2)<=4 binom(L0,2)q^2<=2mu^2. Bonferroni yields

    mu-2mu^2 <= Pr(Z>=1 | basis compatible) <= mu,
    Pr(Z>=2 | basis compatible) <= 2mu^2.

In particular as r tends to infinity, a fixed compatible basis is already its own maximal compatible subset in its span with probability 1-(1+o(1))mu; conditional on any extra point, the probability of multiple extras is O(mu). Conditional on exactly one, its law approaches uniform on the L0 extra points in total variation: for each x, the probability it is the sole extra lies between q-4(L0-1)q^2 and q; normalize by a denominator between mu-4mu^2 and mu. This describes a *fixed* basis, not an adaptively selected one among exponentially many possible bases. It justifies using a radical certificate to detect isolated simplex witnesses and highlights why the sparse-simplex switching problem does not reduce to dense compatibility.

## 3. Sharp global maximum cardinality over all compatible subsets

Let ambient dimension m tend to infinity and B be uniform random. Let X be any compatible nonempty set, with affine dimension r, cardinality n, L=log2 n and pair-incidence span dimension h. We prove that, with probability tending to one,

    max_X log2 |X| = (12m)^(1/3)(1+o(1)),

without a density hypothesis. More strongly for any fixed c>0, uniformly for compatible sets with L>=c m^(1/3), writing alpha=r/L>=1,

    L^3 (alpha - 1/(2alpha)) <= (6+o(1)) m.          (1)

The o(1) is uniform over these sets. In particular near-maximal compatible sets satisfy r/L ->1 and h/binom(r,2) ->1. These are density and pair-incidence-rank stability, not a claim that X contains a flat of dimension r-o(r).

Proof. The exact rank formula from dependency-code gives R=C(r,3)+d-I, d=hM-h(h+1)/2. The kernel-shadow proof gives I4<=d/3 and I3<=C(r,3), so R>=2d/3. There are at most 2^{m(r+1)+rh} witnesses with fixed r,h, by choosing an affine basis and h extra points spanning P. Each imposes at least 2d/3 independent constraints. Therefore except on an event of probability at most (m+1)^3 2^{-4 log2(m+1)} <=1/(m+1), every compatible X satisfies

    (2/3)d <= m(r+1)+rh+4 log2(m+1).                (2)

Strict vs non-strict equality is harmless: the union bound applies to parameter pairs violating the displayed inequality. Use integer witness count and the lower rank bound, not a union over all subsets.

The previous monomial-downset argument says n <=1+r*2^g, g(g+1)/2<=h, where g is the degeneracy of the graph of selected quadratic monomials. Thus for L>=c m^(1/3), since r<=m and log2(m+1)=o(L), g>=L-log2(2r)=(1-o(1))L, and h>=(1-o(1))L^2/2. Also r>=L and grows uniformly. Since d>=h(M-1)/2, the rh term in (2) is o(d) uniformly. The remaining right side is (1+o(1))mr. Hence

    d <= (3/2+o(1))mr.

As a function of integer h in [0,M], d is nondecreasing: d(h+1)-d(h)=M-h-1>=0. Evaluate at the integer floor of (1-o(1))L^2/2 supplied by the degeneracy bound (clipped at M if needed). Using r>=L and uniform r,L->infinity gives

    d >= (1-o(1)) (L^2 r^2/4)(1-L^2/(2r^2)).

The factor in parentheses lies in [1/2,1], so the relative error is uniform. Combining and dividing by r proves (1). Since alpha-1/(2alpha) is strictly increasing for alpha>=1 with minimum 1/2, (1) implies L^3<=(12+o(1))m. Sets with L=o(m^(1/3)) are irrelevant to the maximum; the same bound for all sets follows for instance by applying (1) with c=1. The earlier quadratic-plucker/QUADRATIC_PLUCKER.md Theorem 3 gives a compatible affine flat of dimension floor((1-epsilon)(12m)^(1/3)) with high probability for every fixed epsilon>0. It provides the matching lower bound, and is prior W163 work. Convergence in probability follows by fixing epsilon arbitrarily small.

For near-maximal X, inequality (1) forces alpha->1 by strict monotonicity. The same degeneracy bound implies h>=(1-o(1))L^2/2=(1-o(1))M, proving stability. For any compatible X with r growing faster than m^(1/3), (1) supplies a quantitative penalty if L is on the maximal scale. In particular no sparse, high-affine-rank exception can improve the leading compatibility-size threshold. The previous density theorem excluded only sets whose density deficit in the logarithm was o(r); the new theorem covers every compatible set and proves that extremizers necessarily have that density property.

## 4. What this does and does not solve

Compatibility is switch invariant but not monochromaticity. For any adaptive pair switch, a compatible d-flat has a cocycle triple labeling; fixing one anchor expresses the remaining labels as the sum of the three graph-edge values on the other vertices. Ordinary diagonal graph Ramsey then guarantees a monochromatic triple subset of size at least (1-o(1))d/2 (using R_2(k,k)<=4^{k-1}). This applies simultaneously to every switch on a compatible flat, not just predetermined switches. The random quadratic model therefore gives a uniform lower bound of order m^(1/3) on the maximum monochromatic set, but this is still smaller than sqrt(m). It cannot settle the original quadratic-exponent comparison. Also the maximum compatibility size is exponential in m^(1/3), not a bound of that order on monochromatic sets; do not confuse these. The remaining issue is controlling pair switches on isolated or sparse compatible simplex witnesses, not improving the already sharp global compatibility-cardinality threshold.

All geometric and asymptotic claims here are analytic consequences of the previous analytic rank formulas. The finite audit exhausts all basis-compatible polar forms through r=4, samples r=5, checks direct anchored tetrahedron equations against the radical and all mixed rows on the closure, and verifies the exact marginal counts and cube identities. The Lean file supplies general algebraic closure lemmas and a finite Boolean cube identity, not a kernel formalization of the full threshold. Prior techniques: standard linear-algebra kernels, Boolean monomial downsets, Bonferroni, ordinary Ramsey and Gaussian flat counts. External priority of the application is unconfirmed. No official checker or upstream result claimed.
