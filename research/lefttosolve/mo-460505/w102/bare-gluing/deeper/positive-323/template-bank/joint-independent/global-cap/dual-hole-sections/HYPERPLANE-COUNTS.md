# Hyperplane sections of the three projective hole directions

Consider a candidate ternary translation design with the W102 parameters. Its 1,093 projective directions split into the 112 short directions $S$, the 327 hole directions $D$, and the other 654 nonshort directions $L$. The 109 vector hosts each have four short directions, three distinct holes, and six directions in $L$. The nine nonshort directions belong to exactly one host each. Two different host planes have at most one projective point in common, and any such point is short. All conclusions below are necessary properties of this vector-host regime.

The local signed classification identifies the four short points as a quadrangle and the three hole points as its diagonals. See the [local signed census](https://github.com/tharunekam/math-work/commit/27522cbf7d0a2620363282caf70daaa10366e8c8). The weighted short-cap identity used below is in the [original section proof](https://github.com/tharunekam/math-work/blob/b64214ec2bc8459016e98b38bdd3a4be5cb333ce/research/lefttosolve/mo-460505/w102/constructions/CAP-SECTIONS.md) and the [codimension-two notes](https://github.com/tharunekam/math-work/commit/64e9ce101070aa9bd392a59c8c6cc9944264375e).

## Counts on one hyperplane

Fix an ambient projective hyperplane $U$. Write $h,e,t$ for the numbers of vector hosts contained in $U$, cut in an external line of their short quadrangle, and cut in a tangent line, respectively. Set $n(U)=h+t$. In a basis of hole directions, the four short points have homogeneous coordinates $(1,\pm1,\pm1)$. A nonzero normal on the host has one, two, or three nonzero coefficients.

| Intersection with the host | Projective lines of this type | Short points | Holes | Other nonshort points |
|---|---:|---:|---:|---:|
| External | 3 | 0 | 2 | 2 |
| Secant | 6 | 2 | 1 | 1 |
| Tangent | 4 | 1 | 0 | 3 |
| Whole host | 1 host | 4 | 3 | 6 |

On each host, the last column minus the preceding column equals three exactly in the last two rows and equals zero in the first two. The nonshort directions partition across hosts, so
$$
 |L\cap U|-|D\cap U|=3n(U),\qquad
 2|D\cap U|+|S\cap U|+3n(U)=364.
$$
The second identity uses the 364 points of $U$. In particular $2|D\cap U|+|S\cap U|\le364$. The local short count minus the local hole count is one except for an external line, where it is minus two. Writing $m(s)$ for the number of vector hosts containing the short direction $s$ gives
$$
 |D\cap U|=\sum_{s\in S\cap U}m(s)-109+3e
             =|S\cap U|-37+9h+3e.
$$
Here the final equality uses the previously proved identity $\sum_{s\in S\cap U}(m(s)-1)=72+9h$.

Thus $|D\cap U|-|S\cap U|\equiv2\pmod3$ on every hyperplane. Equivalently, for arbitrary projective lifts in $\mathbb F_3^7$,
$$
 \sum_{d\in D}d d^{\mathsf T}=\sum_{s\in S}s s^{\mathsf T}.
$$
Indeed the difference in numbers outside every hyperplane is divisible by three. Evaluation on each linear form gives the associated quadratic form, since $c^2$ indicates $c\ne0$ in $\mathbb F_3$. Polarization determines the symmetric matrix. This compares two different unweighted point sets.

## First and second moments

A linear form qualifies for a host if its restriction is zero or all three coefficients in a hole basis are nonzero. There are nine such restrictions in the 27-element dual of a host. Each lifts to $3^4$ ambient linear forms. Removing zero and dividing by two for opposite forms gives 364 projective hyperplanes.

Two distinct hosts have 121 common qualifying hyperplanes. If their vector spaces intersect trivially, the restriction pairs are independent and give $9^2\cdot3=243$ qualifying ambient linear forms. If their intersection is a ray, it is short in each host. On any fixed short vector, each of the three possible scalar evaluations occurs exactly three times among the nine qualifying restrictions. To see this, rescale basis vectors to make the short point $(1,1,1)$. The zero restriction and the two constant sign triples have zero sum. Three sign triples have sum $1$ and three have sum $-1$. Thus there are $3\cdot3\cdot3=27$ compatible qualifying restriction pairs. Their sum-space has dimension five, so every pair lifts nine ways, again giving 243. Removing zero and identifying opposite forms gives $(243-1)/2=121$.

Double counting incidences and pairs of incidences yields
$$
 \sum_U n(U)=109\cdot364=39{,}676,\qquad
 \sum_U {n(U)\choose 2}={109\choose2}121=712{,}206,\qquad
 \sum_U n(U)^2=1{,}464{,}088.
$$
There is a hyperplane with $n(U)\le35$. Otherwise every term $(n(U)-36)(109-n(U))$ is nonnegative, while the two moments give sum zero. Every $n(U)$ would then be 36 or 109. This is impossible because $39{,}676-36\cdot1093=328$ is not divisible by 73. The variance across hyperplanes is $26{,}063{,}208/1{,}194{,}649>81/4$. If the range were at most nine, the elementary variance bound $(\max n-\min n)^2/4$, obtained by averaging $(n-\min n)(\max n-n)\ge0$, would give at most $81/4$. Hence the range is at least ten.

## Three hosts

For three distinct hosts $A,B,C$, let $T(A,B,C)$ be the sum over collinear projective triples consisting of one nonshort direction from each host. Give a triple weight $(-1)^j$ if exactly $j$ of its directions are holes. Their common qualifying hyperplanes number exactly
$$
 40+3T(A,B,C).
$$
To prove this, choose a primitive complex cube root $\omega$. On all 2,187 ambient linear forms $a$, including zero, put $g_H(a)=3\mathbf 1_{a\text{ qualifies for }H}-1$. Give nonzero vectors in a leaf direction sign $+1$ and those in a hole direction sign $-1$. Then
$$
 g_H(a)=\tfrac13\sum_{x\text{ nonshort in }H}\!\epsilon(x)\,\omega^{a(x)}.
$$
Indeed opposite vectors contribute 2 if annihilated by $a$, and minus one otherwise. The section table evaluates the resulting sum as $9\mathbf 1_{a\text{ qualifies}}-3$, including at $a=0$.

Averaging over all forms, each $g_H$ has mean zero. Products for two distinct hosts also have mean zero, since their nonshort supports are disjoint. In a product for three hosts the surviving terms have $x+y+z=0$. Each collinear projective triple contributes exactly two vector triples with opposite signs of all three vectors and the same weight. It follows that $\mathbb E(g_Ag_Bg_C)=2T/27$. Expanding $27\mathbb E(\mathbf1_A\mathbf1_B\mathbf1_C)$ gives $1+2T/27$, hence $81+6T$ qualifying affine linear forms and $40+3T$ projective hyperplanes.

Consequently every three-host intersection count is $1\pmod3$, and $-13\le T\le27$ follows from the two-host bound. Globally,
$$
 \sum_U {n(U)\choose3}
   =40{109\choose3}+3\sum_{\{A,B,C\}} T(A,B,C).
$$
Unlike the first two moments, the exact third moment records collinearities between different hosts. For a partial host list these identities apply to the completed configuration. Unknown host contributions must still be included.
