# A complete refinement block can be negative in the ones-present region

Date: 2026-11-30 UTC. Repository: `tharunekam/open-math-agents` only.

## Result

For an even integer `r>=2`, define the restricted component

\[
T_r=\sum_{\substack{\lambda\vdash2r-1\\
\ell(\lambda)=r\\\text{every part is }1,2,\text{ or }3}}
\frac{\mathcal M_{2r-1}(\lambda)}{z_\lambda}.
\tag{1}
\]

The moment and denominator are the exact normalized quantities from
[LOG_MOMENT_REDUCTION.md](../LOG_MOMENT_REDUCTION.md). This is a block
inside the complete component `Q_(r,2r-1)`, not the complete component.

**Theorem.** There are infinitely many even integers `r` for which
`T_r<0`. In particular, `T_102<0`, at index `n=203` and excess
`delta=101<r`.

All partitions in this block have a one. Moreover, the block is exactly
one connected component of the size-preserving moves

\[
(3,1)\longleftrightarrow(2,2).
\tag{2}
\]

Thus closing the elementary refinement into all its possible repeated
moves does not give nonnegative blocks. For the negative instances, the
positive contributions in this entire recipient pool have insufficient
total weight to compensate its negative contributions. A global proof
must bring in parts at least four, change cycle count, or use another
grouping.

The full component `Q_(102,203)` and the complete catalogue coefficient
are not calculated here and are not asserted negative. The theorem is
an obstruction to a restricted allocation strategy, not a disproof of
the full ones-present wedge or the catalogue conjecture. No novelty or
Lean-verification claim is made.

## 1. Exact block formula, including all multiplicities

For even `r`, excess `delta<r`, and a partition with parts only one, two,
and three, write the respective multiplicities as `a,b,c`. Then

\[
a+b+c=r,\qquad b+2c=\delta,\qquad a=r-\delta+c\ge1.
\]

The one forces the minimum valuation at each prime to zero. The only
nontrivial local factors are

\[
J_2=\frac{2+(-1)^b}{3}
=\alpha_\delta:=\frac{2+(-1)^\delta}{3},\qquad
J_3=\frac{3+(-2)^c}{4}.
\]

Every other prime contributes one. This includes newly admitted primes
in the normalized finite divisor sum as the total degree changes. The
denominator is exactly `a! 2^b b! 3^c c!`, so the whole restricted block
at arbitrary `delta<r` equals

\[
\frac{\alpha_\delta}{4r!}[x^\delta]
\left\{3\left(1+\frac x2+\frac{x^2}3\right)^r
+\left(1+\frac x2-\frac{2x^2}3\right)^r\right\}.
\tag{3}
\]

Indeed, the multinomial coefficients in these powers are
`r!/(a!b!c!)`; the two quadratic coefficients supply respectively
`1/3^c` and `(-2)^c/3^c`. This accounts for every factorial and the
factor `1/4` in the prime-three average.

For the family (1), `delta=r-1` is odd, hence `alpha_delta=1/3`.
Define the integers

\[
A_r(v)=[x^{r-1}](1+3x+vx^2)^r,\qquad
N_r=3A_r(12)+A_r(-24).
\tag{4}
\]

Rescaling `x` by six in (3) gives the exact identity

\[
\boxed{T_r=\frac{N_r}{12\,r!\,6^{r-1}}\qquad(r\ge2\text{ even}).}
\tag{5}
\]

The denominator is strictly positive, so `T_r` and `N_r` have the same
sign. The analytic argument below concerns the rescaled integer sequence
`N_r`, not a generating function for the full catalogue coefficients.

## 2. Why this is a complete refinement block

At `delta=r-1`, every partition in (1) is uniquely parametrized by

\[
0\le c\le\frac r2-1,\qquad
b=r-1-2c,\qquad a=c+1.
\tag{6}
\]

When `c>=1`, applying `(3,1)->(2,2)` decreases `c` by one, increases
`b` by two, and decreases `a` by one. The resulting multiplicities are
again those in (6). Repetition reaches `c=0`. Conversely, the reverse
move connects successive values until `b=1` at the upper endpoint.
Thus (6) is a single finite chain containing every allowed pattern.

Any sequence of elementary refinements starting with parts at most
three stays inside this block. It has no larger part available to
split, and the only nontrivial use of a one is (2). If the total block
is negative, no partition of this recipient pool into groups can make
every group nonnegative while preserving all actual contributions.
Equivalently, the sum of its positive weights is smaller than the
absolute sum of its negative weights. Reusing a positive recipient
more than its actual weight would not be a valid allocation.

## 3. Exact targeted negative example

The integer coefficient formula is

\[
A_r(v)=\sum_{c=0}^{\lfloor(r-1)/2\rfloor}
\binom rc\binom{r-c}{r-1-2c}
v^c3^{r-1-2c}.
\tag{7}
\]

At `r=102`, this sum has 51 terms. Exact arithmetic gives

```text
A_102(12) =
6487680976933021614468950963082638719832426439150417305731249148833833749482502183625372666857186946

A_102(-24) =
-161709342099196129190337514044268447065850022250392040220357573260936444411580742889099829142510434830

N_102 = 3*A_102(12) + A_102(-24) =
-142246299168397064346930661155020530906352742932940788303163825814434943163133236338223711141938873992
```

Consequently `T_102=N_102/(12*102!*6^101)<0`.

The script `verify_three_size_block.py` checks this one index by three
routes: the multinomial sum (7), independent truncated integer
polynomial multiplication, and direct arithmetic Ramanujan moments for
all 51 partition shapes. For the last route, the relevant normalized
sum is

\[
\frac12\sum_{d\in\{1,2,3,6\}}\frac{
c_d(1)^a c_d(2)^b c_d(3)^c}{d}.
\tag{8}
\]

The factor `1/2` is the reciprocal of
`(1+1/2)(1+1/3)=2`. A one annihilates all higher local prime powers;
primes at least five cancel against their normalizers because `r` is
even. Thus (8) equals the full normalized finite moment, rather than a
truncated approximation. The script computes each `c_d(k)` from its
divisor definition and confirms the resulting block agrees exactly
with (5). It performs no scan over `r`, `n`, or excess ranges.

## 4. An explicit generating function for the rescaled signs

For `v!=0`, put

\[
C_r(v)=[x^r](1+3x+vx^2)^r,\qquad C_0(v)=1,
\]

and define `A_0(v)=0`. Expanding the central coefficient gives

\[
C_r(v)=\sum_{c=0}^{\lfloor r/2\rfloor}
\binom r{2c}\binom{2c}c3^{r-2c}v^c.
\]

Summing first over `r-2c` and then using the binomial series yields

\[
\mathcal C_v(t):=\sum_{r\ge0}C_r(v)t^r
=\frac1{\sqrt{1-6t+(9-4v)t^2}}.
\tag{9}
\]

To verify the formal summation explicitly,

\[
\mathcal C_v(t)=\frac1{1-3t}
\sum_{c\ge0}\binom{2c}c
\left(\frac{vt^2}{(1-3t)^2}\right)^c,
\]

and `sum_c binom(2c,c)z^c=(1-4z)^(-1/2)`. Every coefficient uses
finitely many summands, so these are also formal identities. The
square-root branch in (9) is the one with value one at zero.

Taking constant terms in `(x^(-1)+3+vx)^r` gives

\[
C_{r+1}(v)=3C_r(v)+2vA_r(v).
\tag{10}
\]

For clarity, the two off-center terms have the same contribution after
multiplication by their displayed weights: swapping the counts of
`x^(-1)` and `vx` multiplies the corresponding coefficient by `v`.
Thus one is `vA_r(v)` and the other is also `vA_r(v)`. Equation (10)
holds also at `r=0` with the stated convention.

It follows that

\[
\boxed{
\mathcal A_v(t):=\sum_{r\ge0}A_r(v)t^r
=\frac{(1-3t)\mathcal C_v(t)-1}{2vt}.}
\tag{11}
\]

The apparent singularity at zero is removable. Let

\[
\mathcal E f(t)=\frac{f(t)+f(-t)}2,\qquad
G(t)=3\mathcal E\mathcal A_{12}(t)
+\mathcal E\mathcal A_{-24}(t).
\tag{12}
\]

Then the coefficient of `t^r` in `G` is `N_r` for even `r` and zero
for odd `r`.

## 5. Dominant nonreal singularities

For `v=-24`, the square-root polynomial is

\[
D_-(t)=1-6t+105t^2.
\]

Its simple roots are

\[
\zeta_\pm=\frac{3\pm4i\sqrt6}{105},\qquad
|\zeta_\pm|=R:=\frac1{\sqrt{105}}.
\tag{13}
\]

At either root, `1-3zeta` and `2v zeta` are nonzero. Therefore
`A_(-24)(t)` has a genuine inverse-square-root singularity there.
The reflected function is analytic at the same point, since

\[
D_-(-\zeta)=1+6\zeta+105\zeta^2=12\zeta\ne0.
\]

For `v=12`, the closest root of its square-root polynomial
`1-6t-39t^2` has modulus

\[
R_+=\frac1{3+4\sqrt3}>\frac1{\sqrt{105}}=R.
\tag{14}
\]

Indeed,

\[
105-(3+4\sqrt3)^2=24(2-\sqrt3)>0.
\]

Thus both `A_12(t)` and its reflection are analytic at every point of
modulus at most `R`. In (12), only the unreflected `A_(-24)` is
singular at `zeta_+`, with nonzero coefficient `1/2`. No cancellation
is possible there. Conversely, all terms are analytic for `|t|<R`, as
is seen directly by factoring the quadratic and using the convergent
binomial series on each factor. Hence the Taylor radius of `G` is
exactly `R`.

Nevertheless, `G` is analytic in a neighborhood of the positive real
point `t=R`. The polynomial `D_-(t)=(1-3t)^2+96t^2` has no real zero,
and the two `v=12` terms are analytic there by (14). A local analytic
square-root branch exists at each of these nonzero values and agrees
with the branch continued from zero.

## 6. Why there must be infinitely many negative coefficients

We give the needed positive-coefficient singularity lemma explicitly,
so no asymptotic formula or equidistribution assumption is required.

**Lemma.** A real power series with finite positive radius of
convergence `R` whose coefficients are eventually nonnegative cannot
extend analytically to a neighborhood of the real point `R`.

**Proof.** Subtracting a finite polynomial reduces to the case in which
all coefficients `a_n` are nonnegative; neither the radius nor analytic
extendibility at `R` changes. Suppose such an extension exists. For
each `k`, continuity of the `k`th derivative as a real argument tends
to `R` from below, and monotonicity of the nonnegative coefficient
sums, give

\[
f^{(k)}(R)=\sum_{n\ge k}(n)_k a_n R^{n-k}<\infty.
\]

Choose `epsilon>0` smaller than the radius of an analytic Taylor
expansion about `R`. Its value at `R+epsilon` is finite. All terms of
this Taylor expansion are nonnegative, so rearranging them gives

\[
\begin{aligned}
\sum_{k\ge0}\frac{f^{(k)}(R)}{k!}\epsilon^k
&=\sum_{n\ge0}a_n\sum_{k=0}^n
\binom nk R^{n-k}\epsilon^k\\
&=\sum_{n\ge0}a_n(R+\epsilon)^n<\infty.
\end{aligned}
\]

This contradicts the original radius `R`. All interchanges are of
nonnegative sums and can equivalently be justified by increasing
finite partial sums. The lemma follows. ∎

The series `G` has real coefficients, finite positive radius `R`, and
is analytic at the positive point `R`, as proved above. Its
coefficients therefore cannot be eventually nonnegative. Infinitely
many are negative. Every odd coefficient of `G` is zero, so infinitely
many of the negative coefficients are `N_r` with even `r`. Equation
(5) proves the theorem.

## 7. What this rules out and what remains

This result is stronger than an isolated negative local moment: the
entire closed refinement chain with allowed sizes one, two, and three
can have negative total, and does so infinitely often. It rules out
an allocation whose positive recipients are restricted to that chain,
regardless of the number of refinement steps or how collisions are
managed. The obstruction lies inside `r>delta`, so availability of
ones does not remove it.

It does not rule out positivity of the complete ones-present
component. Contributions using parts at least four are outside the
block, and cancellation across different even cycle counts remains
available for the full coefficient. The negative fourth-order
component already known elsewhere in this repository is a separate
phenomenon. Neither negative result is evidence of a negative full
catalogue value without the rest of the sum.

The report's infinite-family conclusion uses the explicit generating
function and the proved analytic lemma, not the targeted numerical
example. The example is included as a compact exact certificate and a
check on all normalizing constants. Source and output hashes are bound
in `MANIFEST.json`; peer review and kernel verification are not claimed
by the author-run arithmetic script.
