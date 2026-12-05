# Projective diagonal points of the native short quadrangles

Assume a putative 2,187-point geometry with all translations of the seven-dimensional vector space over the ternary field acting by automorphisms, geometric lines of size three and geometric planes of size 27. Its projective short directions form a cap $S$ of size 112. There are 109 geometric vector planes, understood projectively as planes of order three. Each has four short and nine nonshort directions. Each nonshort belongs to exactly one such plane. The number $d(s)$ of these planes containing a fixed short $s$ is 1 modulo 3. These are the previously established hypotheses in [CAP-SECTIONS.md](../../../../../../constructions/CAP-SECTIONS.md). The local signed-orbit description is in [TRANSLATION-PLANE.md](../../../../../../constructions/TRANSLATION-PLANE.md).

Let $T$ consist of the projective directions of the nonzero signed sums of geometric lines. Write $A$ for the remaining nonshort directions. Every hypothetical geometry in this class satisfies

$$
 |S|=112,\quad |T|=327,\quad |A|=654,\qquad
 \sum_{s\in S}v_s v_s^{\mathsf T}
 =\sum_{t\in T}v_t v_t^{\mathsf T}
 =\sum_{a\in A}v_a v_a^{\mathsf T}
 \quad\text{in }\mathbf F_3^{7\times 7}.
$$

Here $v_x$ is either nonzero vector lifting the projective point $x$. Negating a lift leaves its outer product invariant.

## Local quadrangle

Let $H$ be one geometric vector plane. Its four short directions form a projective quadrangle $Q$. For a nonaffine orbit of geometric lines, the three projective difference directions occupy three points of a projective line and the fourth point is its projective sum direction. The fourth point is nonshort. If it were short, its affine parallel class and the three difference directions of the long orbit would make their two-dimensional vector subspace closed on all its pairs. A noncollinear triangle in that nine-point subspace would have its generated plane there, contradicting plane size 27. The three nonaffine line orbits partition the nine local nonshort difference directions.

Choose coordinates in $H$ so that $Q$ consists of $a,b,c,a+b+c$. The first three are independent since $Q$ is a cap. All three coefficients of the fourth are nonzero, so rescaling the three basis vectors gives the displayed form. In base-three encoding $x+3y+9z$, taking the smaller of each opposite pair, this is $Q=\{1,3,9,13\}$.

The only three projective lines missing $Q$ are

$$
 \{4,10,14,15\},\qquad \{4,11,12,16\},\qquad \{5,10,12,17\}.
$$

Each long orbit uses one such line. Two three-point subsets of one four-point line overlap, so the three long orbits use three different lines. Each pair of lines intersects, and their three distinct intersections $4,10,12$ must each be omitted by at least one of the two corresponding three-point orbits. There are only three omissions in total. The omitted sum directions are therefore precisely these three intersections. They are also the diagonal points of $Q$, the intersections of the three pairs of opposite secants. They have projective lifts $a+b,a+c,b+c$.

Each of the other six nonshort directions lies on exactly one secant of $Q$. The three diagonal points lie on two secants each. In particular, the global short cap is complete. Every nonshort point is already on a secant in its own compulsory vector plane. There are exactly two choices of which external line omits each diagonal point, the two cyclic orientations of the three lines. Consequently there are two possible partitions into long difference triples for each quadrangle and eight independent candidate sign choices per partition. The prior full local Steiner verification tests these signed candidates. The direct checker enumerates all 234 quadrangles and verifies the incidence, orientation and Gram identities below.

## Unweighted Gram identities

In any pair of coordinate positions, expand the two products of coordinates in each quadratic term. The diagonal term $aa^{\mathsf T}$, and likewise the ones for $b,c$, occurs twice on each side. Each mixed ordered term occurs once. Thus

$$
 aa^{\mathsf T}+bb^{\mathsf T}+cc^{\mathsf T}
 +(a+b+c)(a+b+c)^{\mathsf T}
 =(a+b)(a+b)^{\mathsf T}+(a+c)(a+c)^{\mathsf T}+(b+c)(b+c)^{\mathsf T}.
$$

The Gram sum of all thirteen projective directions in $H$ is zero modulo three. This follows by summing first over all 27 vectors in three coordinates. Every diagonal coordinate sum has a factor of nine and every off-diagonal sum has a factor of three. Every nonzero projective class occurs twice and two is invertible. The identities persist under the linear inclusion into the ambient seven-dimensional space. Since the sum over $Q$ equals the sum over the three diagonal points, the sum over the remaining six is the same in characteristic three.

Across the 109 planes, each nonshort direction occurs once. The nonzero total directions number $3\cdot109=327$, leaving $6\cdot109=654$ others. Each short occurs $d(s)\equiv1\pmod3$ times, so summing the local identities yields the asserted unweighted matrices. This supplies 28 symmetric coordinate equations comparing the short indicator with the nonzero projective total indicator. A signed assignment $D(d)=t\ne0$ necessarily places the projective point of $t$ among these diagonal points.

## Exact sections

For a projective hyperplane $J$ let $h,s,t,e$ count respectively the vector planes contained in $J$ and those whose intersection line with $J$ is a secant, tangent, or external line to its local short quadrangle. The following numbers count the short, diagonal, and other points of that individual section.

| Section in one host | Short | Diagonal | Other |
| --- | ---: | ---: | ---: |
| Whole projective plane | 4 | 3 | 6 |
| Secant | 2 | 1 | 1 |
| Tangent | 1 | 0 | 3 |
| External line | 0 | 2 | 2 |

It follows that

$$
 |T\cap J|=3h+s+2e,\qquad |A\cap J|=6h+s+3t+2e,
 \qquad |A\cap J|-|T\cap J|=3(h+t).
$$

In particular, every hyperplane has at least as many other nonshort directions as nonzero total directions. The earlier weighted-short section identity gives
$\sum_{u\in S\cap J}d(u)=|S\cap J|+72+9h$. Counting short incidences in the section table yields $4h+2s+t$. With $h+s+t+e=109$, subtraction gives

$$
 |T\cap J|+37=|S\cap J|+9h+3e.
$$

Hence $|T\cap J|\equiv |A\cap J|\equiv |S\cap J|-1\pmod3$. The same modular relation follows by evaluating the global Gram matrices on a normal covector of $J$. The constraints apply to the translation family as a whole. They leave the existence of the underlying geometry and the registered problem unresolved.

## Reproduction

Run the coordinate audit from the W102 checkout.

```bash
node research/lefttosolve/mo-460505/w102/bare-gluing/deeper/positive-323/template-bank/joint-independent/global-cap/verify-quadrangle-gram.mjs
```

The audit checks 234 unordered quadrangles, 468 orientations of their external lines, and all 3,042 quadrangle–line incidences. The three section types occur 1,404, 936, and 702 times in secant, tangent, and external order.
