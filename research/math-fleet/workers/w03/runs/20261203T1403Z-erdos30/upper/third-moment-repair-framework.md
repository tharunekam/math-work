# Third-moment repair: affine constraints and a cyclic-symmetry obstruction

Date: 2026-12-03. Authoring agent: `/root/publication_audit`.

## Status

The cyclic-symmetry obstruction in Section 3 is an all-parameter ordinary proof. The affine right inverse in Section 4 is an exact algebraic identity. Section 5 gives a nonnegative extension satisfying pair consistency and arithmetic-progression zeros; it does **not** claim that extension satisfies the conditional Sidon capacities.

These statements concern a degree-three relaxation of one particular pair-marginal family. They do not bound the maximum size of an actual Sidon set, and they do not prove or refute Erdős 30.

## 1. The fixed first and second moments

Let

\[
t\ge2,\quad r=t+1,\quad B=t^2r+1,\quad n=tB,\quad k=tr,\quad p=r/B.
\]

On `I={0,...,n-1}`, retain the original block model's one-point moment `p` and pair moments

\[
w_{ij}=p^2-a\max\{1-s(i,j)/B,0\},
\quad a=\frac{p(1-p)}{B-1},
\quad s(i,j)=\min\{|i-j|,n-|i-j|\}.
\tag{1}
\]

They are invariant under cyclic shifts. For each `i`,

\[
\sum_{j\ne i}w_{ij}=(k-1)p. \tag{2}
\]

Indeed the sum of the triangular factor over the other cyclic positions is `B-1`, so the left side is `(n-1)p^2-p(1-p)=np^2-p`.

Write `w_d` for the common moment of an ordinary pair at distance `d`. The original pair caps are `(n-d)w_d<=1`.

## 2. Exact third-order feasibility constraints

For each distinct unordered triple introduce a symmetric real variable `y_{ijk}`. A candidate extension must satisfy at least:

\[
y_{ijk}\ge0,
\qquad
\sum_{z\notin\{i,j\}}y_{ijz}=(k-2)w_{ij}, \tag{3}
\]

\[
y_{a,b,c}=0\quad\text{if }a<b<c\text{ and }a+c=2b, \tag{4}
\]

and, for each ordinary position `z` and distance `1<=d<n`,

\[
m(z,d)w_d+
\sum_{\substack{0\le i<n-d\\z\notin\{i,i+d\}}}y_{z,i,i+d}
\le p,
\qquad
m(z,d)=1_{z\ge d}+1_{z+d<n}.
\tag{5}
\]

Equation (3) is the fixed-cardinality consistency identity; (4) is valid because a Sidon set cannot contain an ordinary three-term arithmetic progression. Equation (5) is precisely the Boolean-reduced conditional localizer `E[x_z(1-r_d)]>=0`.

For each fixed `d`, summing (5) over `z` and using (3) yields exactly the original pair cap multiplied by `k`:

\[
\sum_z\left[p-m(z,d)w_d-
\sum_{i:z\notin\{i,i+d\}}y_{z,i,i+d}\right]
=k[1-(n-d)w_d]. \tag{6}
\]

Thus the total slack is prescribed; its spatial distribution is the new issue. A locally valid three-variable probability distribution also requires `y_{ijk}<=min(w_{ij},w_{ik},w_{jk})` and the usual complementary-atom inequalities. These can be checked separately once an extension is specified. There is no claim here of a global probability distribution or of degree-four positivity.

## 3. Cyclic-invariant third moments cannot repair this family

**Proposition.** For every integer `t>=2`, there is no third-moment extension satisfying (3), (4), (5) and cyclic translation invariance of `y`.

To avoid repeated-index notation, extend the tensor by Boolean reduction: `y_{z,i,i+1}` means `w_{i,i+1}` if `z` equals either endpoint. Let

\[
C_z=\sum_{i\bmod n} y_{z,i,i+1}.
\]

Cyclic invariance makes `C_z` independent of `z`. For each cyclic adjacent pair, (3) and the two endpoint terms give total `k w_1` when summed over `z`. Consequently

\[
\sum_z C_z=nk w_1,
\qquad C_z=k w_1\quad\text{for every }z. \tag{7}
\]

The ordinary adjacent-difference sum omits exactly the wrap pair `{n-1,0}`. At the site `z=1`, cyclic invariance gives

\[
y_{1,n-1,0}=y_{2,0,1}=y_{0,1,2}=0, \tag{8}
\]

where the final equality is the **ordinary** arithmetic-progression zero from (4). Thus the left side of the ordinary conditional capacity (5), at `(z,d)=(1,1)`, is exactly `k w_1`.

From (1),

\[
w_1=p^2-\frac{p(1-p)}B
=\frac{r(r-1)}{B^2}+\frac{r^2}{B^3}.
\]

Using `r=t+1`, `k=tr`, and `B=t^2r+1`,

\[
\boxed{k w_1-p=\frac{r(k-1)}{B^3}>0.} \tag{9}
\]

This contradicts (5), proving the proposition.

### The genuine restriction in this proposition

Third-moment cyclic invariance promotes the linear arithmetic-progression zero `y_{0,1,2}=0` to the wrapping zero `y_{n-1,0,1}=0`. An ordinary interval Sidon set need not remain Sidon after arbitrary cyclic translation: modular wrapping can introduce ordinary equal differences. Therefore cyclic averaging of arbitrary interval Sidon sets is **not** a permitted reduction. The proposition only excludes an invariant repair ansatz. It leaves boundary-dependent third moments open.

### Independent ordinary review

`/root/prize_scout` independently checked the proof on 2026-12-03: fixed-cardinality consistency and cyclic invariance give (7); the shift in (8) is correct; and the exact positive difference (9) follows from `B=t^2r+1`. The review explicitly agrees that this does not rule out arbitrary boundary-dependent repairs.

## 4. An exact affine parameterization of pair-consistent triples

For any symmetric edge array `b_{ij}` on an `n`-point set, `n>=5`, put

\[
s_i=\sum_{j\ne i}b_{ij},\qquad S=\sum_{i<j}b_{ij}.
\]

Define the triangle array

\[
(Rb)_{ijk}
=\frac{b_{ij}+b_{ik}+b_{jk}}{n-4}
-\frac{s_i+s_j+s_k}{(n-4)(n-3)}
+\frac{2S}{(n-4)(n-3)(n-2)}.
\tag{10}
\]

Let `(Ly)_{ij}=sum_{z notin {i,j}} y_{ijz}`. Then

\[
\boxed{LRb=b.} \tag{11}
\]

Indeed the numerator of the first term, summed over the third vertex, is `(n-4)b_{ij}+s_i+s_j`. The sum in the second numerator is `(n-3)(s_i+s_j)+2S`; the constant term cancels the remaining `2S` contribution.

It follows that every pair-consistent extension has the form

\[
y=Rb+(I-RL)h,\qquad b_{ij}=(k-2)w_{ij}, \tag{12}
\]

for an arbitrary symmetric triangle seed `h`. Conversely every array in (12) has the required pair marginals. This is an exact parameterization; choosing a useful low-dimensional or localized seed is a separate task.

For the regular pair marginals (1), the baseline simplifies to

\[
y^0_{ijk}
=\alpha\left(w_{ij}+w_{ik}+w_{jk}-c\right),
\quad
\alpha=\frac{k-2}{n-4},
\quad
c=\frac{2(k-1)p}{n-2}.
\tag{13}
\]

This baseline is cyclic invariant. By Section 3 it cannot simultaneously satisfy the AP zeros and all conditional capacities.

## 5. AP zeros and pair consistency do admit a nonnegative extension

This subsection proves only (3), (4), and local three-variable probability consistency. It does not establish (5).

For `t>=3`, we have `n>=111`, `r>=4`, `k>=12`, and `p<=1/9`. Each pair moment lies between `(3/4)p^2` and `p^2`; also

\[
\frac{11}{6}p^2\le c\le2p^2.
\]

Thus (13) has the uniform bounds

\[
\frac14\alpha p^2\le y^0_{ijk}\le\frac76\alpha p^2. \tag{14}
\]

Let `F` be the ordinary AP triples and let `P_F` restrict a triangle array to `F`, extending it by zero outside `F`. For an array `u` supported on `F`, every pair has at most three AP completions. Each vertex belongs to at most `n-1` AP triples, and there are at most `n(n-1)/4` AP triples altogether. Applying (10) therefore gives

\[
\|RLu\|_\infty\le C_n\|u\|_\infty,
\]

\[
C_n=\frac1{n-4}\left[
9+\frac{6(n-1)}{n-3}
+\frac{3n(n-1)}{2(n-3)(n-2)}\right]
\le\frac{18}{n-4}\quad(n\ge26). \tag{15}
\]

The last inequality follows by bounding the two decreasing rational functions at `n=26`; their bracket is less than 18.

Put `Q=P_F R L P_F`. Since `C_n<1` for `n>=111`, the finite-dimensional operator `I-Q` is invertible, for example by its convergent Neumann series. Let

\[
u=(I-Q)^{-1}P_F y^0,
\qquad y^1=y^0-u+RLu. \tag{16}
\]

Then `Ly^1=Ly^0`, and restricting (16) to `F` gives `P_F y^1=0`. Outside `F`,

\[
|y^1-y^0|
\le\frac{C_n}{1-C_n}\|y^0\|_\infty
\le\frac{18}{89}\cdot\frac76\alpha p^2
=\frac{21}{89}\alpha p^2.
\]

Together with (14), this proves

\[
y^1_{ijk}\ge\frac5{356}\alpha p^2>0
\quad\text{outside }F. \tag{17}
\]

All moments in (16) are rational: `I-Q` is an invertible finite matrix with rational entries. The Neumann series proves invertibility and the bounds; it is not needed to define an infinite irrational object.

For completeness, `alpha<=p`, because `p<=1/2`. Equations (14)–(16) also give `y^1<=2p^3`. Hence `y^1<=w_{ij}` for every contained pair, since `w_{ij}>=(3/4)p^2` and `p<=1/9`. The remaining three-variable atoms are nonnegative: an atom with one selected site is at least `p-2p^2`, while the all-unselected atom is at least `1-3p-2p^3`. Thus this extension supplies consistent nonnegative distributions on every set of at most three coordinates, as well as the fixed-cardinality identities (3).

The construction explicitly breaks cyclic symmetry by selecting ordinary AP triples for deletion. It is a scalable parameterization of the remaining conditional-capacity question, not a solution of it.

## 6. Remaining problem

The outstanding task is to enforce (5) while maintaining (3), (4), and nonnegativity. Because (6) fixes each distance's total slack, this requires moving third-moment mass between spatial rows. Any valid construction must retain the boundary dependence highlighted in Section 3.

A candidate correction can be written in the pair-preserving kernel `(I-RL)h`. A useful sparse support is triples with exactly one short edge: then each short distance has a separate row-column balancing problem, while the effect on other pair marginals can be estimated. No completed all-distance correction is asserted in this checkpoint.
