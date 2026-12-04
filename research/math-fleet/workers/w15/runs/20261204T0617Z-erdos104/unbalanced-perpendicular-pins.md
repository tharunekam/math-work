# Unbalanced perpendicular pins: which normalization is already controlled?

Research note, w15, 2026-12-04 UTC. This is an ordinary mathematical deduction
from the primary results cited below, not a Lean declaration or an upstream
claim.

**Conclusion.** For the perpendicular two-support problem, all relative sizes
obey `H = O((t+N)^(12/7))`, hence `H=o((t+N)^2)`. The stronger budget
`H=o(tN)` follows directly from an asymmetric surface bound when
`t/sqrt(N) → ∞`, and from a group-action bound for every fixed power
`t ≥ N^alpha`, `alpha>0`, as `N → ∞`. Iterating the underlying flattening
theorem, with the parameters tracked below, also proves it in the
subpolynomial range `log N / log t = o(log log N)`. These conclusions are
uniform in the actual heights and in their deficit scale. They do **not**
establish `o(tN)` for all `t → ∞` independently of `N`.

## 1. Surface and multiplicity

Let `N` count actual signed blue coordinates on the horizontal axis and let `t`
count distinct positive pin heights on the perpendicular axis. Define
`X={x²: x blue}`, `n=|X|` and `S={h²: h a pin}`. Then `N/2 ≤ n ≤ N` and
`|S|=t`. There is no need here for `h≥1` or comparable deficits. The contact
equation is

\[
 F(s,z,Y)=(s+Y)(z+Y)-4Y=0,
 \qquad (s,z,Y)\in X\times X\times S.
\]

Let `I` be its ordered triple count and `H` the pin-circle incidence count
with two distinct blue contacts. Each `(pin,circle)` supplies two ordered
pairs of distinct blue points. A fixed ordered square-coordinate pair has at
most four ordered lifts to signed coordinates, and a pin and two distinct
horizontal points determine at most one circle. Thus **`H ≤ 2I`**; the bound
also handles square-coordinate loops from opposite signed points. Arbitrary
nonzero signed pin heights can be handled by adding the positive and negative
families, or with another factor at most two for lifts of `Y`.

The polynomial `F` is absolutely irreducible: as a linear polynomial in `z`,
its coefficients `s+Y` and `Y(s+Y)-4Y` are coprime in `C[s,Y]`. It depends
on all three variables. To rule out the local coordinatewise additive
exception, solve on the open set `s+Y≠0`:

\[
 z=g(s,Y)=-Y+4Y/(s+Y),\qquad
 g_s/g_Y=\frac{4Y}{(s+Y)^2-4s}.
\]

A local relation `U(s)+V(Y)+W(g(s,Y))=0` with invertible analytic
coordinate maps requires `g_s/g_Y=U'(s)/V'(Y)` wherever the derivatives
are nonzero. Consequently the mixed derivative of its local logarithm
must vanish identically there. In fact

\[
 \partial_s\partial_Y\log(g_s/g_Y)
 =\frac{2((s+Y)^2-4Y)}{((s+Y)^2-4s)^2},
\]

a nonzero rational function, so it cannot vanish on any nonempty open
chart. Thus neither exceptional alternative of Solymosi–Zahl applies. The
coordinatewise interpretation of the additive exception is stated explicitly
in Raz–Sharir–de Zeeuw, Theorem 1.1(ii), cited below.

## 2. Asymmetric Elekes–Szabó

Solymosi–Zahl, **Theorem 1.4**, bounds a nonexceptional fixed surface's
real triple count, for sorted set sizes `a≤b≤c`, by
`O((abc)^(4/7)+b sqrt(c))`. Permuting the polynomial as necessary yields

| Sizes | Bound for `I` | Bound divided by `tn` |
|---|---|---|
| `t ≤ n` | `O(t^(4/7)n^(8/7)+n^(3/2))` | `O(n^(1/7)/t^(3/7)+sqrt(n)/t)` |
| `n ≤ t` | `O(t^(4/7)n^(8/7)+n sqrt(t))` | `O(n^(1/7)/t^(3/7)+1/sqrt(t))` |

For `t≤n`, the second term explains the sufficient threshold
`t/sqrt(n)→∞`. At `t` comparable to `sqrt(n)` this particular inequality
does not give little-o. For `n≤t` the ratio is `O(t^(-2/7)+t^(-1/2))`.

For comparison, using the pin set in the square-root position of the
older Raz–Sharir–de Zeeuw **Theorem 1.2** gives
`I=O(sqrt(t)n^(4/3)+t+sqrt(t)n)`, which already suffices when
`t/n^(2/3)→∞` in the small-pin case. Its *other permutation*, with a blue
set in the square-root position, gives
`I=O(n^(7/6)t^(2/3)+n+sqrt(n)t+n^(3/2))`. This already gives relative
little-o at `t/sqrt(n)→∞`. Thus the newer theorem improves the balanced
exponent, not that pin threshold.

**Total point count:** pad all three real sets to cardinality
`L=max(t,n)`. The balanced theorem gives `I=O(L^(12/7))` with the same
fixed polynomial. Since `L≤t+N`, the claimed total-size little-o follows
**for all relative sizes**, even where the `tN` budget below is open.
Equivalently, large imbalance already makes the elementary bound
`H≤tN` negligible relative to `(t+N)^2`; the balanced theorem rules out
quadratic density when the parts are comparable.

This also bounds the number of three-rich unit circles on a finite set
supported entirely on **two perpendicular lines** by `O(P^(12/7))`, where
`P` is the total number of points. No line contains three points of one
circle. Choose an orientation in which two contacts are on one line and
the third is off it on the other; sum the bounds for both orientations and
both pin signs. A possible shared origin causes no problem: a valid third
pin can be chosen off the two-contact line. This does not reduce arbitrary
planar sets, or arbitrary one-contact configurations, to two supports.

## 3. Rich Möbius transformations, including a subpolynomial range

Write `g_Y(s)=-Y+4Y/(s+Y)`. It is a projective involution. Distinct
parameters give distinct transformations, as `g_Y(∞)=-Y`. On `X`, the
triple density is exactly

\[
 p=I/(tn)=\frac{1}{t}\sum_{Y\in S}\frac{|X\cap g_YX|}{n}.
\]

We first check the nonconcentration hypothesis needed in Jing–Zou. Use
the following involutory lifts in `GL_2(R)` (their uniform law is symmetric):

\[
 M_Y=(2\sqrt Y)^{-1}
 \begin{pmatrix} -Y&4Y-Y^2\\1&Y\end{pmatrix},
 \qquad M_Y^2=1,\qquad \det M_Y=-1.
\]

Let `G` be the generated matrix group. Its projective kernel has size at
most two: a scalar real matrix of determinant `±1` is `±I`. Any nontrivial
abelian projective subgroup preserves the set of one or two complex fixed
points of one of its nonidentity elements. Thus for any abelian subgroup
of `G` with nontrivial projective image, all transformations in one coset
map a prescribed one of those fixed points to at most two possible targets.
For finite source `u` and target `v`, the equation `g_Y(u)=v` is

\[
 Y^2+(u+v-4)Y+uv=0,
\]

so allows at most two `Y`. An infinite source or target allows at most one.
If the subgroup has trivial projective image, a coset allows just one
projective transformation. Hence **every abelian coset contains at most
four generators**, without assumptions on the heights' arithmetic.

The fixed-parameter consequence now follows directly from Jing–Zou,
**Theorem 1.3**, applied to the faithful *projective* action in `PGL_2`.
In characteristic zero and dimension two its relevant subgroups are
abelian; triples of distinct projective points have trivial stabilizer, so
only `O(n²)` ordered triples can have nontrivial stabilizer. If
`t≥n^alpha` for fixed `alpha>0`, choose a fixed `r>1/alpha` (and `r≥1`)
to get `I ≤ t n^(1−sigma(alpha))` for large `n`. The exponent is not
uniform in `alpha`.

### Tracking the flattening estimate directly

The following is a deduction from Jing–Zou **Theorem 2.3**, not a claim
that their fixed-`r` incidence theorem is uniform in `r`. Let `mu` be the
uniform probability measure on the `t` lifted involutions. For any abelian
coset `xJ`, every positive convolution power has

\[
 \mu^{*j}(xJ)\le4/t:
\]

condition on the first `j−1` factors and use the original coset bound on
the last factor. Each convolution power is symmetric. Theorem 2.3, in
characteristic zero and dimension two, applies with `K=t/4` to each of
these powers. Its uniform flattening factor is `C(t/4)^(-c)` with absolute
`c,C>0`. For sufficiently large `t`, absorb `C4^c` into `t^(c/2)` and
write `a=c/2`. Iteration starting from `||mu||_2=t^(-1/2)` gives

\[
 \|\mu^{*2^m}\|_\infty\le\|\mu^{*2^m}\|_2
 \le t^{-1/2-am},\qquad m\ge1.                       \tag{1}
\]

Let `T` be projective averaging by `mu` on the counting-measure Hilbert
space and `f=1_X/sqrt(n)`. It is self-adjoint with `⟨Tf,f⟩=p`. Jensen's
inequality for its spectral measure gives
`p^(2^m) ≤ ⟨T^(2^m)f,f⟩`. A projective map taking at least three distinct
members of `X` into `X` is determined by ordered source and target triples;
there are at most `n^6` such maps, with at most two lifts each in `G`.
Every other map has normalized overlap at most `2/n`. Splitting the
average for the high convolution power accordingly and using (1) yields

\[
 p^{2^m}\le 2/n+2n^6t^{-1/2-am}.                     \tag{2}
\]

For `n,t` large take `m=max(1,ceil(8 log n/(a log t)))`. The second term
is at most `2/n²`; in particular `p ≤ (3/n)^(1/2^m)` for `n≥2`. If

\[
 \frac{\log n}{\log t}=o(\log\log n),
\]

then `2^m=(log n)^{o(1)}`, so this bound tends to zero. It includes, for
example, `t=n^(1/sqrt(log log n))`, which is smaller than every fixed power
of `n`. More explicitly, a sufficiently small positive absolute constant
`b` allows `log n/log t ≤ b log log n`, since this ensures
`2^m ≤ O((log n)^(1/2))` on taking `b≤a/(16 log 2)`.

This argument leaves open `o(tN)` when `t→∞` is much smaller, e.g.
`t=log n`. In that range the `2^m`-th root in (2) loses the gain. Neither
this calculation nor a fixed fourth-moment estimate is a bound on the full
regular spectral radius tending to zero. For bounded `t` very different
from the quantifier `t→∞`, even the `tN` little-o can be false: a single
pin with `0<h<2` can pair arbitrarily many positive blue coordinates via
its nontrivial involution, giving `N/2` circles on `N` points for even `N`.

## Primary sources

* József Solymosi and Joshua Zahl, *Improved Elekes–Szabó type estimates
  using proximity*, Section 1, Theorem 1.4.
  [Primary paper](https://arxiv.org/pdf/2211.13294).
* Orit E. Raz, Micha Sharir and Frank de Zeeuw, *Polynomials vanishing on
  Cartesian products: The Elekes–Szabó theorem revisited*, Theorems 1.1
  and 1.2. [Primary paper](https://arxiv.org/pdf/1504.05012).
* Yifan Jing and Tingxiang Zou, *A group-action Szemerédi–Trotter theorem
  and applications to orchard problems in all characteristics*, Theorems
  1.3 and 2.3; Section 3 also details the cost of iterated convolution.
  [Primary preprint, v2](https://arxiv.org/html/2411.13084v2).
