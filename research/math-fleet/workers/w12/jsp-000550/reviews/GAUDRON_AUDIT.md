# Gaudron's inequality in the five-term and six-term proofs

The five applications in the submitted length-five proof and the four in the submitted length-six proof satisfy the hypotheses of Gaudron's Theorem 3.1. An independent exact calculation recovers every claimed starting bound for the integer lattice reduction. This audit accepts the documented Mordell–Weil group computations and the algebraic height and integration certificates as inputs. It checks their use, including the unsigned sizes and the signed point at infinity, replays the local witnesses for the required nonperiodicity, and replays both submitted terminal verifiers.

The length-five submission uses this argument for product ratios 2, 3/2, 4, 6 and 12. Its 4/3 and 3 branches use arithmetic descent and a finite Jacobian sieve. The separate, subsequent unrestricted product theorem for 4/3 and 3 has its own audit in `general/last-two-review`. The length-six submission uses all four rows of its scalar product reduction. The variable in its elliptic logarithm estimate is the **squared** doubled center.

## The field, the row and the graph

Let $J$ denote the Jacobian of dimension $d=2$ or the elliptic curve of dimension $d=1$. Let $r$ be the rational rank, $N=r+1+d$, and $A=J^N$. Write $D_P$ for the class of the moving rational point and $D_\alpha$ for the class of the signed pole. All group endpoints lie in the specified real embedding of $k=\mathbb Q(\alpha)$. Its degree $D$ is five or three. In degree five the radicands 2, 3/2, 4, 6, 12 have a prime valuation prime to five, so the valuation of a fifth root forces a ramification index divisible by five. In degree three every cubic has no rational root. The rational line bundle for the group calculation is the Kummer bundle geometrically equivalent to $2\Theta$, or $2[O]$ on the elliptic curve. One description for the Jacobian is the pullback of the rigidified Poincaré bundle by the graph of its rational principal polarization. This gives an ample symmetric bundle over the original field and $h^0(J,L)=2^d$. The projective embedding by $L^{\otimes3}$ in Gaudron's §3.1 leaves the theorem's height and metric attached to $L$. [Gaudron, §§3.1–3.3](https://www.numdam.org/article/ASENS_2006_4_39_5_699_0.pdf)

Use the fixed tuple $p=(2G_1,\ldots,2G_r,2D_\alpha,0,\ldots,0)$. Gaudron allows each $u_i$ to be any complex tangent logarithm with algebraic exponential. In particular each specified nonzero real period is a valid logarithm of zero. A class $sD_P=\sum n_iG_i$ and the actual primitive real periods give an integral row $b=(n_1,\ldots,n_r,-s,m_1,\ldots,m_d)$ with $\sum b_i u_i=2sv$, where $v$ is the short signed integral. The comparison takes place in the real tangent space. Two real logarithms of the same point differ in the real period lattice. For coefficient twelve choose $1\le s\le S$ using the given index bound. Elsewhere take $s=1$. Set $c=\gcd(b)$ and let $\phi:A\to J$ have primitive row $w=b/c$. The identity $c\phi(p)=2s(D_P-D_\alpha)$ holds directly, including when $s>1$.

Gaudron's algebraic group is $V_0\times A$, with $W_0=\ker d\phi$, $V_0=\operatorname{Lie}(A)/W_0$ as additive group, $u_0=0$, and $W$ the graph of the quotient map $\lambda$. The codimension $t=d$. Every connected algebraic subgroup over the algebraic closure is $V'\times B$. Indeed project to the abelian factor and quotient the vector group by the vector kernel. The resulting map from the abelian subvariety $B$ to an affine vector group is zero by properness. Modulo $W$, the image of the subgroup tangent is $V'+\lambda(\operatorname{Lie}B)$. By geometric simplicity $\phi(B)$ is either zero or $J$. In the latter case this image is all $V_0$, by characteristic zero. In the former case any membership of $mp$ forces $m\phi(p)=0$. The trace witnesses below rule that out for **all** positive $m$, covering the whole range in hypothesis (1). Hypothesis (2) requires $t=1$ and avoidance of every strict connected subgroup in the abelian factor. In dimension one the zero endpoint for the period puts $p$ in such a subgroup. Thus every row uses $y=1$. [Gaudron, printed pp. 707–709](https://www.numdam.org/article/ASENS_2006_4_39_5_699_0.pdf#page=9)

For the two curves with no real branch point, the two lifts between successive upper roots meet once, and the conjugate pair of cycles on the lower half completes an integral homology basis. The two conjugate sums give the primitive real periods. For 4, 6 and 12 the four arcs from the rightmost real branch point give an intersection matrix of Pfaffian one. Conjugation swaps the arcs in pairs, so again their two sums span the real lattice. On all genus-two curves the tangent Hermitian matrix in the real differential coordinates is $2H^{-1}$ for $H_{ij}=(i/2)\int\omega_i\wedge\overline{\omega_j}$. At length six the cubic has one real branch root. Traversing the real oval gives the primitive real period $\Omega$. Two conjugate cycles on the elliptic curve intersect once and give lattice area $\Omega\operatorname{Im} U$. Its tangent Hermitian coefficient for $2[O]$ is twice the reciprocal of that area. These normalizations agree with Gaudron's Riemann form in (1). The numerical files use the doubled point logs and undoubled primitive periods in precisely these coordinates.

The signed divisor calculation gives $\operatorname{Tr}D_\alpha=3[O_--O_+]-[R-O_+]$ at length five, where $R$ is the sixth zero of $z-5(at^3-b)$ for ratio $b/a$. At length six the function $h-2(\ell^2-b/a)$ on the quartic gives $\operatorname{Tr}P_\alpha=2B-P_{b/a}$. In particular the latter calculation picks the point on the limiting branch with $h=2(\alpha^2-b/a)$. The rational torsion groups vanish. The following good reductions witness nonzero $[(\#J(\mathbb F_p))/D]\operatorname{Tr}D_\alpha$. If $D_\alpha-D_P$ were torsion its trace would instead yield $\operatorname{Tr}D_\alpha=D D_P$. The five genus-two Jacobians here have geometric endomorphism ring $\mathbb Z$ by Zarhin's theorem and verified $S_6$ branch action. Each witness uses an irreducible sextic, a five-cycle and a transposition at good primes. Transitivity plus the five-cycle gives double transitivity, so conjugates supply all transpositions. An elliptic curve is geometrically simple. [Zarhin, Theorem 2.1](https://arxiv.org/abs/math/9909052)

| Length | Product ratios in order | Trace witness primes | Finite group orders |
|---|---|---|---|
| 5 | 2, 3/2, 4, 6, 12 | 127, 53, 29, 163, 103 | 14640, 2980, 1005, 31070, 10615 |
| 6 | 2, 5/2, 5, 10 | 11, 17, 19, 13 | 15, 24, 21, 18 |

## Integral quotient, normalization and height bound

Bézout gives an integer section to the primitive row, extending by the same integer multiplication and addition formulas on a semistable model. Thus the quotient of integral tangent modules equals the integral tangent module of $J$. Its quotient norm is $\|z\|_J/\|w\|_2$, by minimizing the norm of lifts or using the lift $z\mapsto(w_i z/\|w\|_2^2)_i$. Scaling the metric adds $d\log\|w\|_2$ to the normalized determinant degree. The graph distance in the orthogonal sum is $\|2sv\|_J/(c\sqrt2\|w\|_2)$. Indeed the quotient map is an isometry on the perpendicular complement of its kernel and the distance from a point on one axis to the diagonal contributes $1/\sqrt2$. Formula (23) now gives
$$
 \check h(W_0)=-h_F(J)+\tfrac d2\log(\pi/2)+d\log\|w\|_2 .
$$
Semistable base change preserves the absolute normalized degree. It leaves $D=[k:\mathbb Q]$ in the numerical theorem unchanged. The additive point in (8) is the integral trivial summand $(1,0)$ of norm one, so every $h_{\mathcal O(1)}(mu_0)=0$. [Gaudron, pp. 706–707 and Proposition 4.7, p. 715](https://www.numdam.org/article/ASENS_2006_4_39_5_699_0.pdf)

Pazuki's Corollary 1.3(1) for the principal polarization at level two gives $|h_\Theta-h_F/2|\le6\cdot2^{2d}\log(2^{2d})\log(\max(1,h_\Theta)+2)$. Its top differential metric has squared norm $i^{d^2}(2\pi)^{-d}\int\eta\wedge\bar\eta$, as in Gaudron §4.3.3. The geometric symmetric principal representative may be chosen after extension for this absolute theta height. At the origin the coordinates are the level-two theta constants. For $d=2$ their nonzero eighth powers are, projectively, products of twelve integral branch differences by Thomae. For $d=1$ their fourth powers are projectively the three integral root differences. A common scale, permutations and root-of-unity phases preserve the height. Finite places then contribute at most zero in these coordinates and the Euclidean archimedean correction from sup norm is at most $d\log 2$. The bounds on scaled differences in the checker give respectively $|h_F|<1500,2000,2000,2000,2000$ at length five and $|h_F|<200$ at length six. Gaudron's parameter in (9) uses $h_F(J)+(d/2)\log 2$. [Pazuki, Definition 2.1, §2.3, Corollary 1.3](https://www.numdam.org/item/BSMF_2012__140_1_19_0.pdf) · [Kopeliovich and Zemel, classical Thomae identity](https://www.ams.org/tran/2019-372-10/S0002-9947-2019-07764-4/S0002-9947-2019-07764-4.pdf) · [Jacobi's elliptic identities](https://dlmf.nist.gov/23.6.i)

## The nine numerical applications

Use $H=0$, $\varepsilon=e$ and the common $\log a_i=A_*$ shown below. In Gaudron (14) all $g_i/t=1$. Its multiplier outside $\log b'+\mathfrak a$ is $c_8\mathfrak a^{1/t}(1+D\mathfrak a A_*)^N$, with $c_8=[10(g+t)]^{13(g+t)^2/t}$ and $g=dN$. Here $b'$ denotes Gaudron's height parameter. For $T=\log x$ at length five or $T=\log X$ at length six, the chosen $\log b'$ equals $D(B_0+2\log S+\log(1+T))$, taking $S=1$ in all full-basis rows. The entries for $\mathfrak a$ are strict upper bounds.

| Length and ratio | $g,t,D,N$ | $c_8$ | $A_*$ | $\mathfrak a$ | $B_0$ | Integer multiplier digits | $T<10^h$ | $\lVert b\rVert_\infty<10^j$ |
|---|---|---|---:|---:|---:|---:|---:|---:|
| 5, 2 | 14,2,5,7 | $160^{1664}$ | 42 | 10000 | 1512 | 3714 | 3725 | 1866 |
| 5, 3/2 | 16,2,5,8 | $180^{2106}$ | 40 | 11000 | 2020 | 4803 | 4808 | 2407 |
| 5, 4 | 16,2,5,8 | $180^{2106}$ | $2^{22}$ | 11000 | 2050 | 4843 | 4849 | 2600 |
| 5, 6 or 12 | 18,2,5,9 | $200^{2600}$ | $2^{22}$ | 11000 | 2050 | 6087 | 6093 | 3200 |
| 6, all four | 5,1,3,5 | $60^{468}$ | $10^7$ | 1000 | 250 | 888 | 893 | 500 |

The multiplier digit count uses the ceiling of the positive $t$-th root of the displayed integer bound on $\mathfrak a$. For the initial cutoffs the verifier checks the scalar inequality at $10^h$, and checks its linear left-hand side increases faster than its logarithmic right-hand side at every larger argument. The check retains $S$ in the graph distance, the quotient height and the integer row. It succeeds for coefficient twelve using both $S<10^{31}$ and $S<10^{130}$.

The second verifier reads the actual 512-place intervals, including both period columns in genus two. It bounds the polarized vector norms, the metric spectral norm, the inverse matrix and the original integer row. With $\hat h(\sum n_i G_i)=s^2\hat h(D_P)$, the supplied Gram and moving height estimates first bound the rational-generator coefficients. Applying the inverse real period matrix to $2sv-\sum n_i u_i+s u_\alpha$ then bounds every period coefficient. The terminal verifiers independently regenerated ten five-term lattice stages and eight six-term stages from the production data, with both submitted outputs reproduced byte for byte.

## Reproduction

From this audit directory use the following commands. The native trace replay uses PARI/GP 2.17.2. The primary calculation accepts the earlier group ranks, canonical-height comparisons and certified quadratures. These are documented separately in the source-hash list.

```sh
sha256sum -c MANIFEST.sha256
sha256sum -c INPUTS.sha256
python3 verify.py | cmp - numeric.json
PYTHONDONTWRITEBYTECODE=1 python3 inputs.py | cmp - analytic.json
python3 replay_witnesses.py --gp /path/to/gp | cmp - witnesses.json
```

The submitted length-five and length-six directories each have a `verify.py`. Running each in its own directory and comparing its stdout with `verification.txt` gives the two stored terminal outputs. The covered conclusion is the stated result for fixed lengths five and six. General interval length remains open.
