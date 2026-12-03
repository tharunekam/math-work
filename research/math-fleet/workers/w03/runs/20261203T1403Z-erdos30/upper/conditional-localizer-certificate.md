# Conditional Sidon localizers: exact inequality and a restricted certificate obstruction

Date: 2026-12-03. Authoring agent: `/root/publication_audit`.

## Status and scope

The weighted inequality below is proved for every integer Sidon set. The diameter-weighted dual is also an ordinary mathematical proof, valid for every ambient diameter; its conclusion is not extrapolated from finite optimization.

The obstruction concerns one specific way of using the localizers: sum them with nonnegative scalar weights, replace every triple coefficient by one uniform lower bound, replace every pair coefficient by one uniform lower bound, and replace every row sum by one uniform upper bound. It does **not** obstruct general degree-three moment relaxations, position-sensitive coefficients, sums of squares, or combinations with other constraints. It does not prove or refute Erdős 30.

No Lean build has been attempted for these statements. Root controls formalization and remote publication.

## 1. Exact weighted inequality, including endpoint pairs

Fix an integer `D >= 2` and write `I = {0,...,D}`. For `A subset I`, put `x_z = 1_A(z)` and

\[
r_d=\sum_{i=0}^{D-d}x_i x_{i+d},\qquad 1\le d\le D.
\]

If `A` is Sidon, each positive difference has at most one representation, so `r_d` is zero or one and

\[
x_z(1-r_d)\ge0. \tag{1}
\]

Let `beta(z,d) >= 0` be arbitrary, and define

\[
B_z=\sum_{d=1}^D\beta(z,d),
\]

\[
P(a,b)=\beta(a,b-a)+\beta(b,b-a)\quad(a<b),
\]

\[
C(a,b,c)=\beta(a,c-b)+\beta(b,c-a)+\beta(c,b-a)\quad(a<b<c).
\]

Multiplying (1) by `beta(z,d)` and summing gives exactly

\[
\boxed{\quad
\sum_{\substack{a<b\\a,b\in A}}P(a,b)
+\sum_{\substack{a<b<c\\a,b,c\in A}}C(a,b,c)
\le\sum_{a\in A}B_a.
\quad} \tag{2}
\]

To verify the expansion, consider a term `beta(z,d) x_z x_i x_{i+d}`. If `z=i` or `z=i+d`, Boolean idempotence leaves a pair monomial and contributes to `P(i,i+d)`. Otherwise the three distinct positions have one increasing ordering `a<b<c`; the three choices of `z` give exactly the three terms in `C(a,b,c)`. This also works when `a,b,c` form an arithmetic progression: no terms are lost or divided by symmetry.

Suppose there are numbers `B >= 0`, `q >= 0` with

\[
B_z\le B,\qquad P(a,b)\ge q,\qquad C(a,b,c)\ge1. \tag{3}
\]

For the moment, the last condition ranges over every ambient triple. If `k=|A|`, (2) yields

\[
q\binom{k}{2}+\binom{k}{3}\le Bk. \tag{4}
\]

For `k>0`, this is

\[
q\frac{k-1}{2}+\frac{(k-1)(k-2)}6\le B. \tag{5}
\]

These are the scalar certificates analyzed below. A nonunit positive uniform triple lower bound can be reduced to (3) by scaling every weight, `B`, and `q` by its reciprocal.

## 2. A diameter-weighted dual with the pair term retained

Define

\[
S_z=\sum_{i=0}^D|i-z|
=\frac{z(z+1)+(D-z)(D-z+1)}2.
\]

For fixed `z,d`, let

\[
F_z^{\rm full}(d)
=\sum_{i=0}^{D-d}\left(\max\{i,i+d,z\}-\min\{i,i+d,z\}\right).
\]

Here `z` is allowed to coincide with either endpoint. The elementary real-line diameter identity gives

\[
2F_z^{\rm full}(d)
=d(D-d+1)+\sum_{i=0}^{D-d}|i-z|+\sum_{j=d}^D|j-z|.
\]

Consequently

\[
2(F_z^{\rm full}(d)-S_z)
=d(D-d+1)-\sum_{j=0}^{d-1}\bigl(|j-z|+|D-j-z|\bigr).
\]

For each `j`, the triangle inequality gives

\[
|j-z|+|D-j-z|\ge|D-2j|\ge D-2j.
\]

Summing, and using `sum_{j=0}^{d-1}(D-2j)=d(D-d+1)`, proves

\[
F_z^{\rm full}(d)\le S_z. \tag{6}
\]

Now sum all ambient triple coefficients with weight `c-a` and all ambient pair coefficients with weight `b-a`. Rearrangement, with precisely the same endpoint split as in (2), gives the identity

\[
\sum_{a<b<c}(c-a)C(a,b,c)
+\sum_{a<b}(b-a)P(a,b)
=\sum_{z=0}^D\sum_{d=1}^D\beta(z,d)F_z^{\rm full}(d).
\tag{7}
\]

Nonnegativity of `beta`, (6), and the row bound yield

\[
\sum_{a<b<c}(c-a)C(a,b,c)
+\sum_{a<b}(b-a)P(a,b)
\le B\sum_{z=0}^D S_z. \tag{8}
\]

All needed totals are exact:

\[
\sum_{z=0}^D S_z
=2\sum_{s=1}^D s(D+1-s)
=\frac{D(D+1)(D+2)}3,
\tag{9}
\]

\[
\sum_{a<b}(b-a)=\frac{D(D+1)(D+2)}6,
\tag{10}
\]

\[
\sum_{a<b<c}(c-a)
=\sum_{s=2}^D s(s-1)(D+1-s)
=\frac{D(D-1)(D+1)(D+2)}{12}.
\tag{11}
\]

Apply the coefficient floors from (3) to (8) and divide by the positive total (9):

\[
\boxed{B\ge\frac{D-1}{4}+\frac q2.} \tag{12}
\]

This is a dual inequality for every feasible choice of the weights. In particular, retaining the endpoint-pair term strengthens the dual; it has not been discarded.

## 3. Allowing the known zero arithmetic-progression monomials

A Sidon set cannot contain a three-term arithmetic progression: the two adjacent positive differences would coincide. Therefore it suffices to require `C(a,b,c)>=1` only for ambient triples with `a+c != 2b`.

The same dual proof applies after omitting the arithmetic-progression triples from the left side of (7). All omitted weights and coefficients are nonnegative. For `m=floor(D/2)`, their total diameter is

\[
T_{\rm AP}
=\sum_{d=1}^m 2d(D-2d+1)
=\frac{m(m+1)(3D+1-4m)}3.
\tag{13}
\]

Dividing by (9), this is

\[
\frac{T_{\rm AP}}{\sum_z S_z}
=
\begin{cases}
\tfrac14,&D\text{ even},\\
\tfrac14-\dfrac{3}{4D(D+2)},&D\text{ odd}.
\end{cases}
\tag{14}
\]

Hence the broader admissible-triple certificate class satisfies

\[
\boxed{B\ge\frac{D-2}{4}+\frac q2,} \tag{15}
\]

with an additional `3/(4D(D+2))` on the right when `D` is odd. The scalar bound (4) is unchanged, because every triple actually present in a Sidon set is admissible. Thus using the degree-three zero equalities for arithmetic progressions does not remove the leading obstruction proved here.

## 4. Bounding the possible endpoint-pair correction

Sum `P(a,b)` over all ambient pairs. For any fixed `z,d`, the coefficient `beta(z,d)` is counted at most twice: once if `z` is the lower endpoint of a valid distance-`d` pair, and once if it is the upper endpoint. Therefore

\[
q\binom{D+1}{2}
\le\sum_{a<b}P(a,b)
\le2\sum_z B_z
\le2(D+1)B.
\]

For `D>0`, this gives the exact bound

\[
\boxed{q\le\frac{4B}{D}.} \tag{16}
\]

When `B=O(D)`, the pair floor is thus only `O(1)`. It contributes an order-`k` correction after division by `k`, not an order-`D` correction when `k` is order `sqrt(D)`.

## 5. Exact scalar-certificate limitation and asymptotic consequence

For the admissible-triple version, take `D>=3`. Then (15) implies `B>0`, and (16) gives, for every integer `k>=2`,

\[
\frac{q(k-1)/2+(k-1)(k-2)/6}{B}
\le\frac{2(k-1)}D
+\frac{2(k-1)(k-2)}{3(D-2)}.
\tag{17}
\]

Consequently **every** scalar certificate (5) in this class is satisfied at each integer `k>=2` for which the right side of (17) is at most one. This is a direct, finite-parameter statement, independent of the existence of a Sidon set of that size.

If `k/sqrt(D)` tends to a constant `c<sqrt(3/2)`, the right side tends to `2c^2/3<1`. In particular it tends to `2/3` for

\[
k=\sqrt D+O(D^{1/4}).
\]

Thus the specified coefficient-flattening method cannot rule out that cardinality scale, regardless of how its nonnegative weights depend on `D`. It cannot recover the known leading constant one from these scalar inequalities alone, let alone improve the quarter-power error. This is stronger than an observation about an isolated finite optimum, but deliberately much narrower than a barrier for the full localizer hierarchy.

In the all-ambient-triples version, replace `D-2` by `D-1` in (17).

## 6. Bounded numerical diagnostic, separate from the proof

A finite linear program minimizing `B` under nonnegative weights, row sums at most `B`, and every ambient triple coefficient at least one gave:

| Ambient positions | Diameter D | Numerical minimum B | B/D |
| --- | --- | --- | --- |
| 7 | 6 | 5/3 | 0.2777777778 |
| 12 | 11 | 10/3 | 0.3030303030 |
| 20 | 19 | 6 | 0.3157894737 |
| 32 | 31 | 10 | 0.3225806452 |

The apparent pattern `B=(D-1)/3` is **not proved** here and is not used by any conclusion. The exact all-diameter dual (12) is sufficient for the claimed limitation. The companion script `localizer_certificate_check.py` records a reproducible bounded diagnostic and integer checks of the sums and load inequality.

## 7. What remains genuinely missing

The exact weighted inequality (2) retains location information in `P`, `C`, and `B_z`. To go beyond the limitation established here, one must exploit that information rather than independently replacing all coefficients by their extrema, or combine the conditional constraints with additional equations or positivity conditions before taking such extrema.

In particular, the following have not been proved:

- a position-sensitive aggregate inequality improving the quarter-power error;
- a feasible degree-three or degree-six pseudomoment countermodel at that error scale;
- any universal obstruction for the full conditional-localizer hierarchy;
- the upper half or the two-sided assertion of Erdős 30.

The old random-block model is not a counterexample to the conditional hierarchy. The independent exact rejection of that model is recorded in `../checks/block-localizer-proof.md`. Its finite cut-weight repair experiments are separate from the certificate obstruction proved here.
