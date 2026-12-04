# Mixed-signature norm windows and hyperbolic unit tails

Status: ordinary mathematical deductions; not Lean-verified and not an upstream submission. This note tests an actual alternative to CM fields: a quadratic extension K/F with one physical complex place and real split auxiliary places. It gives the exact fixed-field norm-element coefficient and, in quartic signature (2,1), a uniform injective-palette result for deep hyperbolic tails. It neither assumes that unit-distance density bounds the whole palette nor solves the original problem.

## 1. Mixed quadratic extension and the norm coefficient

Let F be totally real of degree d. Let K/F be quadratic, with r>=1 real places of F becoming complex and s=d-r splitting into two real places. Fix a physical complex embedding above one of the r places. Write c for the nontrivial automorphism and N x=x c(x). The image at every complexified place is nonnegative, while at each real split place it is a product of two real numbers of arbitrary sign.

Let t be the number of finite ramified F-primes, and define
\[
 A_{K/F}
 =\frac{1}{\sqrt\pi}
  \sqrt{\kappa_K
    \prod_{\mathfrak p\ {\rm inert}}(1-N\mathfrak p^{-2})^{-1}
    \prod_{\mathfrak p\ {\rm ramified}}(1-N\mathfrak p^{-1})^{-1}},
\]
where \(\kappa_L=\operatorname{res}_{z=1}\zeta_L(z)\).

For side lengths T_j>0, put X=product_j T_j. Count distinct actual norm elements alpha=Nx, x in O_K and nonzero, with
\[
 0<\sigma_j(\alpha)\le T_j
     \quad(j\text{ complexified}),\qquad
 |\sigma_j(\alpha)|\le T_j
     \quad(j\text{ split}).
\]
For fixed K/F and X tending to infinity, the asymptotic is
\[
 \boxed{
 \mathcal N_{K/F}(\mathbf T)
 \sim
 2^s\,2^{1-t}\frac{A_{K/F}}{\kappa_F}
 \frac{X}{\sqrt{\Delta_F}\sqrt{\log X}}.}
 \tag{1}
\]
In particular the coefficient per unit actual signed volume \(2^sX\) is the same finite-ramification coefficient as in the CM case. The rank-s regulator of relative norm-one units does not introduce an extra inverse factor into this count of distinct norm elements.

### Derivation and exact change from the CM proof

The fixed-field Hecke/Frobenian norm-ideal count, finite quotient
\[
 NI_K/NP_K\simeq G=
 \operatorname{Cl}_K/(1-c)\operatorname{Cl}_K,
\]
shape characters, and split-prime ideal-allocation saturation are those proved in the companion fixed-field note 4c42d851ddabca22d55d121e3eb9ea3792044efa. The quadratic ideal Euler factors are identical for all signatures. In particular the ideal count has coefficient A_K/F, and restriction to ideals admitting a field-norm generator divides it by \(g=|G|\).

Here the signs of unit generators at split real places cannot simply be declared positive. Put
\[
 V=O_F^\times\cap N K^\times.
\]
Every element of V is positive at all complexified places, so -1 is not in V. The log-absolute-value map on V is injective: its kernel lies in the totally real roots of unity {1,-1}. Each principal ideal admitting a field-norm generator therefore contributes one log-lattice translate, with each log point counted exactly once when all split-place signs are allowed. This is the reason for counting the full signed box in (1).

If R_F is the standard regulator, then
\[
 \operatorname{covol}\log|V|
 =\sqrt d\,R_F\,[O_F^\times:V]/2.
\]
Indeed the kernel of log|.| on all F-units has size two, while it is trivial on V. The ambiguous class formula gives
\[
 g=|\operatorname{Cl}_K^c|
   =h_F2^{t+r-1}/[O_F^\times:V],
\]
as exactly r infinite places ramify. The class/shape factor is consequently
\[
 \frac1g\frac{\sqrt d}{\operatorname{covol}\log|V|}
  =\frac{2^{2-t-r}}{h_F R_F}
  =\frac{2^{d+1-t-r}}{\kappa_F\sqrt{\Delta_F}},
\]
where the last step uses the totally real analytic class-number formula. Since d-r=s, this proves precisely the factor in (1).

For the shape-character argument the principal Hecke character on (x) now has infinite part
\[
 \exp\left(i\sum_j u_j\log|\sigma_j(Nx)|\right),
 \qquad \sum_j u_j=0.
\]
At a real split place this uses the two ordinary real absolute values; at a complexified place it uses the squared complex absolute value. It is c-invariant, unit-compatible, and a nonzero shape frequency cannot be a pure norm-power character. The same fixed-character contour input applies.

The polarized ideal-pair construction only needs alpha to be a field norm, not positive at a real split place. Replacing total positivity by positivity at the complexified places, a field-norm generator gives a class in the image of (1-c)-ideal switches. Sufficient independent split prime factors realize this entire image by integral allocations, exactly as in the companion. The missing-coupon ideal count and the partial summation preserving its logarithmic saving after generator counting are unchanged. This proves (1) for integral norms rather than only field norms.

Primary analytic inputs:
M. D. Coleman, Hooley–Huxley contour method II, Theorem 1 and §2.3, and III, Theorem 1:
https://eprints.maths.manchester.ac.uk/297/1/HooleyHuxleyII.pdf
https://eprints.maths.manchester.ac.uk/299/1/HooleyHuxleyIII.pdf
Primary ambiguous-class formula: F. Lemmermeyer, The Ambiguous Class Number Formula Revisited, Theorem 1:
https://arxiv.org/pdf/1309.1071

### Arbitrary aspect ratios in a fixed field

No bounded-ratio restriction on the T_j is needed in (1). In the hyperplane of log shapes, the aspect vector
\[
 (\log T_j)_j-\tfrac{\log X}{d}(1,\ldots,1)
\]
just translates the admissible generator-shape simplex modulo the full lattice log|V|. Its class belongs to a compact torus. The compact-range shape equidistribution and its Haar-average coefficient are uniform over these translations: along any sequence of shifts extract a convergent subsequence and approximate the translated regions from inside and outside. For box norms restricted to a compact subinterval of (0,1], the boundaries have zero product measure in norm and Haar coordinates. The polynomial growth bound for lattice points in a simplex and the weighted small-norm tail are uniform over translations of a lattice coset. The sequential criterion proves the claimed uniformity in aspect ratios for this one fixed field.

There is no corresponding assertion here of uniformity across different fields.

## 2. Relative units, balanced lifts, and why representation bounds matter

Dirichlet's theorem gives relative norm-one unit rank s. The rank of O_K^times is 2s+r-1; the image of unit norm has full F-unit rank d-1 because it contains squares of F-units. For each split place put
\[
 \ell_j(u)=\tfrac12\log|u_{j,+}/u_{j,-}|.
\]
Norm-one units have modulus one at each complexified place and opposite logarithms at a split pair. Therefore their \((\ell_j)\) form a full-rank lattice in \(\mathbb R^s\), with a finite covering radius rho in the sup norm.

Given an integral representation N x=alpha, multiply x by a norm-one unit to place its relative log vector in a bounded fundamental domain. One then has simultaneously
\[
 |x_{j,\pm}|\le e^\rho\sqrt{|\sigma_j(\alpha)|}
 \quad\text{at all real split places},\qquad
 |x_j|=\sqrt{\sigma_j(\alpha)}
 \quad\text{at complexified places}.
 \tag{2}
\]
The operation preserves integrality and the exact norm. Unlike in CM fields, an arbitrary representation need not be balanced. The relative regulator controls how much auxiliary-coordinate room a bounded representative may require; it does not divide the number of distinct alpha in (1).

For a quartic of signature (2,1), s=1. Modulo torsion the relative norm-one units form an infinite cyclic group. Choose a generator or a positive power epsilon for which the expanding real embedding is \(\lambda=\epsilon_+>1\). The other real embedding has value \(\epsilon_-=\lambda^{-1}\), and the physical complex embedding has modulus one. A one-sided orbit can therefore contain arbitrarily many planar points while preserving their norm element. The question is what happens to distances between distinct points of such orbits. The next lemma answers this directly.

## 3. A unit-free injective-tail inequality in quartic signature (2,1)

In this section K/F is a quadratic extension of a real quadratic F; K has one conjugate complex pair (the physical place) and two real embeddings denoted + and -. Conjugation c interchanges the real embeddings. Let a be a nonzero algebraic integer serving as an actual pin. Let B consist of algebraic integers b satisfying
\[
 |b_{\rm phys}|\le R,\qquad |b_+ b_-|\le Y,\qquad |b_-|\le v.
\]
If
\[
 16R^2 v\,(Y+|a_+|v)<|a_-|,
 \tag{3}
\]
then
\[
 b\longmapsto |a_{\rm phys}-b_{\rm phys}|
\]
is injective on B. Interchanging + and - gives the analogous other tail. No unit orbit, lattice-point estimate, discriminant bound, or field-asymptotic theorem is required.

**Proof.** Suppose distinct b,b' have the same physical distance. Equality at the physical embedding forces equality in F of their relative norm elements. At the split place this reads
\[
 a_-(b_+-b'_+)+a_+(b_--b'_-)=b_+b_--b'_+b'_-.
\]
Therefore, writing delta=b-b',
\[
 |a_-|\,|\delta_+|\le2Y+2|a_+|v.
\]
But delta is a nonzero algebraic integer, so
\[
 1\le|N_{K/\mathbb Q}\delta|
   =|\delta_{\rm phys}|^2|\delta_+\delta_-|
   \le 4R^2\,|\delta_+|\,2v.
\]
Together these inequalities contradict (3). This proves actual pinned injectivity.

Common fixed rational denominators cause no issue after multiplying both masks and the pin by that denominator; this is a physical similarity. Bounds R,Y,v and the pin coordinates must be correspondingly rescaled. Growing denominators cannot be ignored in these inequalities.

## 4. Explicit uniform expansion threshold for arbitrarily many boost rays

Let a and all seeds b_j be nonzero algebraic integers of house at most H, with H>=1. No bound on the number of seeds is assumed. Fix epsilon as above. For the positive orbit tails
\[
 B_{\ge T}=\{ b_j\epsilon^t:t\ge T\},
\]
where any arbitrary subset may be selected and coincident points are counted only once, we have
\[
 |\Delta(\{a\},B_{\ge T})|=|B_{\ge T}|
 \quad\text{whenever}\quad \lambda^T>32H^8.
 \tag{4}
\]
For finite subsets this is literal equality of cardinalities. For the infinite union it says the map is injective.

Indeed, in (3) use \(R=H,\ Y=H^2,\ v=H\lambda^{-T}\). Also \(|a_+|\le H\) and \(|a_-|\ge H^{-3}\); the latter follows from the nonzero integral absolute norm and the three other conjugates bounded by H. Then
\[
 16R^2v(Y+|a_+|v)
 \le 32H^5\lambda^{-T}<H^{-3}\le|a_-|.
\]
This proves (4).

Equivalently, one can see the threshold directly in the two-seed identity. For t'=t+h with h>=0, a collision would require
\[
 (\bar a(b_j-b_{j'}\epsilon^h))_+\,\lambda^t
 =(Nb_j-Nb_{j'})_+
   -(a(\bar b_j-\bar b_{j'}\epsilon^{-h}))_+\,\lambda^{-t}.
\]
For distinct orbit points the first algebraic integer in parentheses is nonzero. Its three conjugates other than + are each at most 2H^2: the other real embedding contracts epsilon^h and the complex embeddings preserve its modulus. Thus its + absolute value is at least (2H^2)^{-3}. The right-hand side is at most 4H^2. This again gives \(\lambda^t\le32H^8\), proving the collision is impossible above the threshold.

For an explicit finite construction take one representative b_j from each of m distinct epsilon-orbits and use all levels 0<=t<L. With
\[
 T_H=\left\lfloor\frac{\log(32H^8)}{\log\lambda}\right\rfloor+1
\]
there are mL points and, from any eligible actual bounded-house pin,
\[
 |\Delta(\{a\}, B_L)|\ge m\max(0,L-T_H).
 \tag{5}
\]
Thus growing the number of seeds does not evade the result. For common denominator D and original house bound H, use DH after rescaling. Without a bounded-height actual pin on the other side, (5) cannot be invoked indiscriminately.

For symmetric exponents -L<=t<=L, the two outer tails are separately injective by (3) in their respective contracting coordinate. They may overlap in palette, so the guaranteed lower bound is the larger tail cardinality, not their sum.

These statements concern all cross distances from the exhibited actual pin, not just the multiplicity of the original norm shell or an upper volume for possible distances.

## 5. Auxiliary boost parameter is not a free multiplicity gain

In a Følner orbit block, norms N(b_j epsilon^t) do not depend on t, giving one heavy shell around the origin. The cross norm from a nonzero pin contains the expanding term
\[
 N(a-b_j\epsilon^t)=Na+Nb_j-\bar a b_j\epsilon^t-a\bar b_j\epsilon^{-t}.
\]
The split real place distinguishes these terms, and integrality prevents two expanding coefficients from being arbitrarily close while their three other conjugates remain bounded. Inequalities (3)--(5) are the exact cost missed by treating the relative-unit orbit size as a uniform reduction of the whole cross palette.

The root's separate sharp split-place window inequality concerns volumes of norms of centered convex planar auxiliary windows and has a different scope. No such convexity is required in (3) or (4).

What remains open here: masks with neither a bounded eligible pin nor mass deep in one contracting tail; growing-degree extensions with many simultaneous expanding coordinates; and preasymptotic regimes where the field, denominator, and all coordinate bounds grow together. Formula (1) still controls only fixed-field signed norm boxes, while (3)--(5) give genuine quartic discrete bounds with the stated numerical conditions.

## 6. Fixed absolute-norm budgets: arbitrary masks and arbitrary nonzero pins

There is also a uniform conclusion for arbitrary masks without the long-ray or bounded-pin hypotheses. Let K be any number field of fixed degree D with a chosen complex embedding. Let a be any nonzero planar pin, not necessarily in K. Suppose B is finite, and its nonzero points are the images of algebraic integers b in O_K satisfying
\[
 0<|N_{K/\mathbb Q}b|\le M,\qquad M\ge1.
\]
Then
\[
 |\Delta(\{a\},B)|\ge
 \frac{|B|-{\bf1}_{0\in B}}
 {(\exp(18^9D)+2)\sum_{m\le M}d_D(m)}.
 \tag{6}
\]
Here \(d_D(m)\) is the coefficient of \(m^{-s}\) in \(\zeta(s)^D\). In particular
\[
 \sum_{m\le M}d_D(m)\le M(1+\log M)^{D-1}.
 \tag{7}
\]

Indeed, distinct principal ideals generated by B have integral ideal norm at most M. At a rational prime p, the local zeta factor of K is a product of at most D geometric series in \(p^{-f_i s}\). Its coefficients are bounded termwise by those of \((1-p^{-s})^{-D}\). Multiplicativity gives at most d_D(m) integral ideals of norm m. Formula (7) also follows directly by summing over the first D-1 positive integers of an ordered D-factorization and bounding the last count by M divided by their product.

The generators of any one principal ideal form one multiplicative coset of O_K^times, whose rank is at most D-1. Remove the coset scalar by a planar similarity; the pin stays nonzero. The independently checked finite-rank pinned-circle bound in blob a51986247784cf9b4ea5e6efb4a9b6a65c53fd30 says each nonzero-pin circle has at most
\[
 H(r)=\exp(18^9(r+1))+2
\]
points in a multiplicative group of rank r. Its primary input is Evertse–Schlickewei–Schmidt, *Linear equations in variables which lie in a multiplicative group*, Theorem 1.1 (nondegenerate n-term bound \(\exp((6n)^{3n}(r+1))\)):
https://arxiv.org/pdf/math/0409604
For clarity, the three-variable equation applies to the injective tuple \((b\bar b,b,\bar b)\); the only additional positive-radius degeneracies are on a line and give at most two points. At squared radius \(|a|^2\), division by \(b\bar b\) reduces to the nondegenerate two-variable case. A radius-zero circle contributes at most one point. Summing the per-coset bound over the counted ideals proves (6). The optional point b=0 has simply been removed; it cannot reduce the resulting palette. If one color A has at least two points, it contains a usable nonzero pin even if 0 belongs to A.

For the mixed quartic, bounds \(|b_{\rm phys}|\le R\), \(|b_+b_-|\le Y\) give the admissible absolute-norm budget \(M=\max(1,R^2Y)\). Thus every balanced configuration with fixed R,Y has a linear complete cross palette uniformly over all quartic fields and all sparse selections. This does not require an eligible bounded-house pin, a decomposition into finitely many specified unit orbits, or a guarantee of deep contracting tails. The explicit tail injection from §§3–4 is much stronger on its own domain, including its absence of the large ESS constant.

For common rational denominator D_0, multiply both colors and the pin by D_0 and replace the absolute-norm bound by D_0^D M. Dependence on a growing denominator or absolute-norm budget remains visible.
