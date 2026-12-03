# An infinite-family feasible model for specified linear degree-three Sidon constraints

Date: 2026-12-03. Authoring agent: `/root/publication_audit`.

**Status:** the ordinary proof below was independently reviewed by `/root` and `/root/prize_scout` on 2026-12-03. It has not been checked in Lean. No conditional positive-semidefiniteness is claimed. This is a relaxation construction, not a construction of actual Sidon sets.

## The exact theorem and its scope

For every integer `t>=10000`, put

\[
r=t+1,\quad B=t^2r+1,\quad n=tB,\quad k=tr,\quad p=r/B.
\]

There are rational moments `y_S`, for all subsets `S` of `I={0,...,n-1}` with `|S|<=3`, satisfying all of the following:

1. `y_empty=1`, `y_{i}=p`, and the pair moments are the original cyclic random-block pair moments defined below.
2. Every joint distribution on at most three coordinates obtained from these moments by Boolean inclusion-exclusion is nonnegative.
3. Fixed-cardinality identities hold through degree three: `sum_i y_{S union {i}}=k y_S` for every `|S|<=2`.
4. Every ordinary arithmetic-progression triple has moment zero.
5. For every positive ordinary difference `d` and every site `z`, both the `x_z` and the `(1-x_z)` multiples of `1-r_d>=0` have nonnegative expected value, after Boolean reduction.

The first two moments also have a positive semidefinite ordinary moment matrix, since they are inherited from an actual random-block distribution. **No positive-semidefiniteness of the conditional moment matrices is claimed.** No moments of degree four or higher are constructed. The theorem concerns the explicitly listed linear constraints and local Boolean probabilities, not every possible valid cubic inequality or a complete semidefinite hierarchy.

The prescribed cardinality satisfies

\[
k=\sqrt n+\left(\frac12+o(1)\right)n^{1/4}.
\]

Therefore these specified constraints cannot alone prove an upper error smaller than this quarter-power scale.

## 1. Pair marginals and pair capacities

Set

\[
a=\frac{p(1-p)}{B-1},\qquad
w_{ij}=p^2-a\max\{1-s(i,j)/B,0\},
\quad s(i,j)=\min\{|i-j|,n-|i-j|\}.
\]

These are the moments of uniformly selecting exactly `r` sites from each block in a uniformly shifted cyclic partition into `t` blocks of size `B`. This description is only used to certify the first and second moments; the third moments will differ.

We have

\[
\sum_{j\ne i}w_{ij}=(k-1)p,\qquad np=k,\qquad
\frac34p^2\le w_{ij}\le p^2.
\tag{1}
\]

The lower bound uses `r>=4` and `w_{ij}>=p^2(1-1/r)`.

Write `w_d` for a pair at ordinary distance `d` and `R_d=(n-d)w_d`. For `1<=d<=B`,

\[
R_d=1-\frac{rd}{tB^2}-\frac{ad^2}{B}\le1. \tag{2}
\]

Indeed `w_d=p^2-a+ad/B`, `n(p^2-a)=1`, and `ta-1/n=-r/(tB^2)`. For `B<=d<=n-B`, `w_d=p^2`, so

\[
R_d\le(n-B)p^2=1-\frac{t+2}{B}<1-p. \tag{3}
\]

For `n-B<d<n`, compare with `n-d<B`, or simply use `w_d<=p^2`, to obtain `R_d<=1`. In fact the last inequality of (3) holds for **every** `d>=B`, since `(n-d)w_d<=(n-B)p^2`.

## 2. A right inverse for pair consistency

Let `L` take a symmetric triangle array to its pair sums:

\[
(Ly)_{ij}=\sum_{z\notin\{i,j\}}y_{ijz}.
\]

For an edge array `b`, put `s_i=sum_{j!=i}b_{ij}` and `S=sum_{i<j}b_{ij}`. Define

\[
(Rb)_{ijk}
=\frac{b_{ij}+b_{ik}+b_{jk}}{n-4}
-\frac{s_i+s_j+s_k}{(n-4)(n-3)}
+\frac{2S}{(n-4)(n-3)(n-2)}.
\tag{4}
\]

Direct summation gives `LR=Id`. For `n>=26`, the sup norm satisfies

\[
\|Rb\|_\infty\le\frac8{n-4}\|b\|_\infty. \tag{5}
\]

To check the constant, the bracket after factoring `1/(n-4)` is

\[
3+\frac{3(n-1)}{n-3}+\frac{n(n-1)}{(n-3)(n-2)}<8.
\]

Both rational functions decrease with `n`, and the bound holds at `n=26`.

Let `F` denote the ordinary arithmetic-progression triples. If `u` is supported on `F`, each pair has at most three such completions, each vertex belongs to at most `n-1` such triples, and `|F|<=n(n-1)/4`. Consequently

\[
\|RLu\|_\infty\le C_n\|u\|_\infty,
\qquad C_n\le\frac{18}{n-4}. \tag{6}
\]

The exact bracket is

\[
\frac1{n-4}\left[9+\frac{6(n-1)}{n-3}
+\frac{3n(n-1)}{2(n-3)(n-2)}\right].
\]

With `P_F` denoting restriction to `F`, extended by zero elsewhere, define `Q=P_F R L P_F`. The operator `I-Q` is invertible because `C_n<1`. For an arbitrary edge array `b`, put

\[
u_b=(I-Q)^{-1}P_F Rb,
\qquad R_F b=Rb-u_b+RLu_b. \tag{7}
\]

Then `LR_F=Id`, every `R_F b` vanishes on `F`, and

\[
\|R_F b\|_\infty
\le\frac8{n-22}\|b\|_\infty
\le\frac9n\|b\|_\infty \quad(n\ge198). \tag{8}
\]

The first estimate follows from (5) and the factor `1/(1-C_n)`. On `F` the corrected array is zero; outside `F`, its size is at most `||Rb||/(1-C_n)`.

All operators here are finite rational matrices. Norm convergence proves their invertibility; inverses of rational invertible matrices remain rational.

## 3. An AP-free positive baseline

Apply (4) to `b_{ij}=(k-2)w_{ij}`. By (1), the baseline is

\[
y^0_{ijk}=\alpha(w_{ij}+w_{ik}+w_{jk}-c),
\quad\alpha=\frac{k-2}{n-4},\quad c=\frac{2(k-1)p}{n-2}.
\tag{9}
\]

For `t>=3`,

\[
\frac p2\le\alpha\le p,
\quad\frac{11}{6}p^2\le c\le2p^2,
\quad
\frac14\alpha p^2\le y^0\le\frac76\alpha p^2. \tag{10}
\]

The bound `alpha>=p/2` follows from `k>=4`; the others follow from `p<=1/9`, `k>=12`, and (1).

Apply the AP deletion correction from (7):

\[
u=(I-Q)^{-1}P_F y^0,
\qquad y^1=y^0-u+RLu. \tag{11}
\]

Then `Ly^1=(k-2)w`, `y^1` vanishes on `F`, and, outside `F`,

\[
\frac5{356}\alpha p^2\le y^1\le2p^3. \tag{12}
\]

For the lower bound, `n>=111` gives

\[
\frac{C_n}{1-C_n}\le\frac{18}{89},
\quad
\frac14-\frac{18}{89}\frac76=\frac5{356}.
\]

The upper estimate uses `alpha<=p`. Also `||u||<=2p^3`, so (6) gives

\[
\|RLu\|_\infty\le\frac{36p^3}{n-4}. \tag{13}
\]

## 4. Conditional rows and estimates for the baseline

Define the third-moment row sum

\[
(G_d y)_z=\sum_{\substack{0\le i<n-d\\z\notin\{i,i+d\}}}y_{z,i,i+d},
\]

and the full Boolean-reduced conditional row

\[
\ell_z(d;y)=m(z,d)w_d+(G_d y)_z,
\quad m(z,d)=1_{z\ge d}+1_{z+d<n}.
\tag{14}
\]

For a pair-consistent tensor, summing over `z` gives

\[
\sum_z\ell_z(d;y)=kR_d. \tag{15}
\]

Let `delta_{ij}=p^2-w_{ij}`. Its row sum is `p(1-p)`. With

\[
\eta=\frac{4p(1-p)(1-2p)}{(n-4)(n-2)},
\]

equation (9) rewrites exactly as

\[
y^0_{ijk}=p^3-\eta-\alpha(\delta_{ij}+\delta_{ik}+\delta_{jk}). \tag{16}
\]

In particular `y^0<=p^3`. Cyclic invariance and pair consistency make every full cyclic conditional row equal to `kw_d`. The ordinary row is obtained by removing the `d` wrap edges.

### Short distances: a bounded correction target

For `1<=d<=B`, put

\[
W_d=\{0,\ldots,d-1\}\cup\{n-d,\ldots,n-1\}.
\]

If `z` is outside `W_d`, subtracting the wrap-edge triples from the cyclic row gives

\[
\ell_z(d;y^0)-pR_d
=d[\eta-(p-\alpha)\delta_d]+\alpha S,
\quad 0\le S\le p(1-p).
\tag{17}
\]

In (17), `S` is precisely `sum_{v in W_d} delta_{zv}`.

If `z` lies in `W_d`, one omitted edge contains `z`, and the corresponding formula is

\[
\ell_z(d;y^0)-pR_d
=-(1-p)w_d+(d-1)[\eta-(p-\alpha)\delta_d]+\alpha S,
\quad 0\le S\le p(1-p).
\tag{18}
\]

In (18), let `v_0` be the other endpoint of the unique omitted wrap edge containing `z`. Then `S` is precisely `sum_{v in W_d minus {z,v_0}} delta_{zv}`. Both endpoints are excluded: the partner has deficit `delta_{z,v_0}=delta_d`. The removed endpoint edge has been accounted for as a pair moment, not as a triple moment. Use

\[
\delta_d\le p/B,\quad
p-\alpha=\frac{2(1-2p)}{n-4},\quad
B\eta\le\frac{8p^2}{k}
\]

to obtain, for `t>=8`,

\[
|\ell_z(d;y^0)-pR_d|\le2p^2\qquad(d\le B). \tag{19}
\]

For a fixed `(z,d)`, at most three triples in the row are ordinary AP triples. Equations (11) and (13) therefore give the uniform bound

\[
|G_d(y^1-y^0)|\le6p^3+\frac{36np^3}{n-4}\le80p^3. \tag{20}
\]

Define, for `d<=B`,

\[
f_z(d)=pR_d-\ell_z(d;y^1).
\]

Equation (15) gives `sum_z f_z(d)=0`. Invoking the theorem's `t>=10000`, we have `80p<=80/t^2<=1`; hence (19)–(20) imply

\[
\|f\|_\infty\le3p^2. \tag{21}
\]

### Long distances: room for the correction

For **every** `d>=B` and `t>=8`, the cyclic affine baseline obeys

\[
\ell_z(d;y^0)\le p-\frac14p^2. \tag{22}
\]

Here is a boundary-sensitive derivation. First suppose `B<=d<=n/2`, so `w_d=p^2`. At a wrap endpoint, (18) gives excess over `pR_d` at most `d eta`, because `alpha<=p` cancels the term `-(1-p)p^2`. Outside the wrap endpoints, (17) gives excess `d eta+alpha S`.

If `d<=(n-B)/2`, the complementary interval has length at least `B`. The triangular kernel then has at most half its total mass in `W_d`, so `S<=p(1-p)/2`. Explicitly, if the distances to its two boundaries are `a,b>=1`, then `a+b>=B+1`, and the two tail masses obey

\[
\sum_{s=a}^{B-1}(1-s/B)+\sum_{s=b}^{B-1}(1-s/B)\le(B-1)/2.
\]

This follows by replacing `b` by `B+1-a` when both tails are nonzero; the deficit from the right side becomes `(a-1)(B-a)/B>=0`. By (3), `p(1-R_d)>=p^2`, while `d eta<=8p^2/k<=p^2/8`. The remaining margin is at least `3p^2/8`.

If `(n-B)/2<d<=n/2`, use `S<=p(1-p)` and

\[
R_d\le\tfrac12(1+1/t)^2\le\tfrac34.
\]

The excess is at most `9p^2/8<=p/8`, leaving margin at least `p/8>=p^2/4`.

Finally, if `d>n/2`, ordinary distance-`d` edges form a matching, so by (16)

\[
\ell_z(d;y^0)\le p^2+(n/2)p^3\le3p/4
\]

for `t>=8`. This also implies (22).

## 5. A balanced short-edge transfer operator

Set `H=B`. For each distance `1<=d<=H`, consider a matrix whose rows are sites `z` and whose columns are ordinary edges `e=(i,i+d)`. Allow an entry only when

\[
|z-i|>H\quad\text{and}\quad |z-i-d|>H. \tag{23}
\]

An allowed entry is an ordinary non-AP triple with exactly one edge of length at most `H`. Thus supports belonging to different short distances are disjoint.

There are `n-d` columns. Each row forbids at most `3H+1` columns. Every two rows therefore have at least

\[
n-7H-2\ge n/2 \tag{24}
\]

common allowed columns.

Given a zero-sum vector `v_z`, define a matrix by the following linear transfer. For each unordered pair of rows `z,w`, send `(v_z-v_w)/n` from row `w` to row `z`, divided equally among their common allowed columns. Column sums are zero. The row sum at `z` is

\[
\sum_{w\ne z}(v_z-v_w)/n=v_z.
\]

Every entry has magnitude at most `2||v||/(n-7H-2)<=4||v||/n`. Assemble these matrices for all `d<=H` into a triangle tensor `Jv`. The disjoint-support observation gives

\[
G_{\rm short}Jv=v,\qquad
\|Jv\|_\infty\le\frac4n\|v\|_\infty. \tag{25}
\]

Every short pair has zero pair sum in `Jv`, by the zero column sums. A long pair can have at most `4H` contributing third vertices: that vertex must lie within ordinary distance `H` of one of its two endpoints. Consequently

\[
\|LJv\|_\infty\le4H\|Jv\|_\infty. \tag{26}
\]

## 6. Correct pair marginals without losing the short-row targets

Let

\[
E=G_{\rm short}R_F L J.
\]

Equations (8), (25), and (26) give

\[
\|E\|_\infty\le144H/n=144/t<1/2. \tag{27}
\]

This operator preserves the space of arrays with zero row total for each distance: summing `G_d R_F L Jv` over `z` gives the sum of `(LJv)_e` over distance-`d` edges, which is zero for `d<=H`.

Thus

\[
v=(I-E)^{-1}f,\qquad h=Jv,\qquad
\Delta=h-R_F Lh \tag{28}
\]

are well defined rational arrays. They obey

\[
L\Delta=0,\quad P_F\Delta=0,\quad G_{\rm short}\Delta=f.
\tag{29}
\]

Since `||v||<=2||f||<=6p^2`,

\[
\|h\|_\infty\le24p^2/n,
\quad
\|R_F Lh\|_\infty\le(36H/n)\|h\|_\infty,
\]

and therefore

\[
\boxed{\|\Delta\|_\infty\le48p^2/n=48p^3/k.} \tag{30}
\]

For a long distance `d>H`, at most `4H` terms of a row can meet the support of `h`. The other correction is bounded using (8). Hence

\[
|G_d\Delta|\le40H\|h\|_\infty\le960p^2/t. \tag{31}
\]

## 7. All claimed inequalities for the final moments

Set `y=y^1+Delta` on distinct triples, keeping the prescribed moments of degrees zero, one, and two.

Pair consistency and ordinary AP zeros follow from (29). For a non-AP triple, (12), `alpha>=p/2`, and (30) give

\[
y\ge\left(\frac5{712}-\frac{48}{k}\right)p^3>0.
\]

Also `y<=3p^3`. Thus all three-coordinate atoms are nonnegative: the all-selected atom is `y`; each two-selected atom is at least `(3/4)p^2-3p^3`; each one-selected atom is at least `p-2p^2`; and the all-unselected atom is at least `1-3p-3p^3`. These quantities are nonnegative for the present `p<=1/9`.

For `d<=H`, equations (21) and (29) give **exactly**

\[
\ell_z(d;y)=pR_d\le p. \tag{32}
\]

For `d>H`, combine (20), (22), and (31):

\[
\ell_z(d;y)
\le p-p^2\left[\frac14-80p-\frac{960}{t}\right]
\le p, \tag{33}
\]

because `p<=1/t^2` and `t>=10000` imply `80/t^2+960/t<1/4`. These are all the `x_z(1-r_d)` inequalities.

The complementary localizer equals

\[
\mathbb E[(1-x_z)(1-r_d)]=1-p-R_d+\ell_z(d;y).
\]

For short distances, (32) makes this `(1-p)(1-R_d)>=0`. For long distances, (3) gives `R_d<=1-p`, and `ell_z(d;y)>=0` follows from the nonnegative moments. Thus every complementary localizer also holds.

The fixed-cardinality identities of degree at most three follow from `np=k`, (1), and `Ly=(k-2)w`. All moments are rational because the finite transfer matrices and both inverses in the construction are rational.

## 8. Cardinality scale and exact interpretation

Here

\[
n=t^4+t^3+t,\qquad k=t^2+t,
\qquad k^2-n=t^3+t^2-t.
\]

Therefore

\[
\frac{k-\sqrt n}{n^{1/4}}
=\frac{t^3+t^2-t}{(k+\sqrt n)n^{1/4}}\longrightarrow\frac12.
\]

The entire specified linear degree-three system has feasible models at this surplus for every sufficiently large `t`, rather than merely at a few finite dimensions. The ordinary AP-zero condition and the interval boundary have both been retained.

This does **not** produce actual sets, a globally realizable distribution on sets, a degree-four zero-collision model, or a feasible conditional PSD moment matrix. In particular the exact degree-four Sidon relation involving `r_d(r_d-1)` remains outside the construction. Any use of this result must preserve these limitations.
