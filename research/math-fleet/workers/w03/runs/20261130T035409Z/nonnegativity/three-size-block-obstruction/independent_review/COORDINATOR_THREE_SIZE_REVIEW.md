# Independent review of the three-size refinement-block obstruction

## Verdict and exact scope

**PASS: the ordinary infinite-family proof and the exact targeted negative
block certificate are correct for the frozen bytes below.** No source
correction is requested.

The theorem proves that infinitely many even `r` have a negative complete
block of partitions of `2r-1` into exactly `r` parts from `{1,2,3}`.
It also proves the exact instance `r=102`, `n=203`. This is a restricted
block inside the full cycle component. The result does not determine
the sign of the complete component, the full ones-present region, or
the catalogue coefficient.

| Frozen item | SHA-256 |
| --- | --- |
| Author proof | `0b7d8028650c33cfcfe148ee4a6520347bcecdc362c3998f2c1a23170d66353b` |
| Author manifest | `8ef1f9dbacd6deddbbab1bc3c211080b577b197514cc2a0c0f2355a8bcdc36e2` |
| Author arithmetic source | `60e23cfcf24263384190aac556d6445e41d91a15343b92ab2d235bfbffa15c07` |
| Author certificate | `2345a94ecd33300cff361420176ca1bbbe1d10b6937d5bb45f315a8363f31b50` |
| Independent replay result | `d81092b4408ab8af2ed8c960e796646ac88b4bcfbd9d719319f0e48dab30b78d` |

All author file lengths and Git blob identities match the manifest. The
two recorded normalization/fixed-excess input hashes also match their
actual files. The proof and arithmetic source were read in full. The
analytical claims were checked directly rather than inferred from the
finite certificate or another review.

## 1. The block is normalized correctly

For multiplicities `(a,b,c)` of one, two, and three, the constraints give
`b+2c=delta`, `a=r-delta+c`. In the stated region `delta<r`, one has
`a>=1`. The one-part kills every nonsquarefree divisor in the moment.

For even `r`, the normalized local factors are exactly

\[
J_2=\frac{2+(-1)^b}{3}=\alpha_\delta,
\qquad J_3=\frac{3+(-2)^c}{4}.
\]

At primes at least five, none of the allowed parts is divisible by the
prime, so the local factor is one. This also justifies dropping the
extra prime cutoff factors; it is not an approximation by a small
modulus. The cycle denominator is `a! 2^b b! 3^c c!`.

The multinomial coefficient in the two quadratic powers is
`r!/(a!b!c!)`. It gives exactly the factors `1/3^c` and `(-2)^c/3^c`
in the prime-three average. At `delta=r-1` with `r` even, `alpha=1/3`.
Replacing `x` by `6x` makes the quadratic parameters `12` and `-24`
and multiplies the coefficient by `6^(r-1)`. Thus the claimed scale

\[
T_r=\frac{3A_r(12)+A_r(-24)}{12\,r!\,6^{r-1}}
\]

has every factor, sign, and factorial correct. Its denominator is positive.

## 2. The connected-block claim has the stated precise meaning

Every allowed partition has the unique parameterization

\[
(a,b,c)=(c+1,r-1-2c,c),\qquad 0\le c\le r/2-1.
\]

The move `(3,1)->(2,2)` sends `(a,b,c)` to `(a-1,b+2,c-1)`.
For `c>=1`, this is the preceding point of the parameter chain and
retains positive `a`. Its reverse connects the next point whenever
`b>=3`; the last point has `b=1`. Therefore the full block is one
connected component of the explicitly specified move graph
`(3,1)<->(2,2)`.

More general forward elementary refinements of a partition with all
parts at most three cannot leave this set: three is the only part
large enough for a nontrivial `(k,1)->(a,b)` replacement with both
new parts at least two, and then `(a,b)=(2,2)`.

The result does not claim this block is closed under unrestricted
inverse refinements. For example, merging two threes could introduce
a five and a one. Such a move introduces a part at least four and is
precisely outside the recipient pool excluded by this theorem. This
distinction is compatible with the report's stated scope.

A negative total over the finite chain makes any exact partition of
that recipient pool into nonnegative groups impossible. Reusing the
same positive mass in multiple groups would violate the original
weights; the obstruction includes that accounting requirement.

## 3. Independent targeted arithmetic replay

The reviewer did not import or rerun the author program. A separate
script, `COORDINATOR_verify_three_size_block.py`, checked only the
specified target `r=102`.

For the offcentral coefficients, it uses a distinct route. The
central generating function satisfies

\[
(1-6t+bt^2)\mathcal C'_v(t)=(3-bt)\mathcal C_v(t),
\qquad b=9-4v.
\]

Consequently

\[
(j+1)C_{j+1}=(6j+3)C_j-bjC_{j-1},\qquad C_0=1,C_1=3.
\]

Computing the coefficients needed for the single target and using
`A_102=(C_103-3C_102)/(2v)` reproduces both recorded integer values
for `v=12,-24` and their exact negative combined numerator. The
integer divisions in the recurrence were all checked for zero remainder.
This is coefficient computation at one specified target, not a search
for a negative index.

Independently, the reviewer used the literal Ramanujan value table

| `d` | `c_d(1)` | `c_d(2)` | `c_d(3)` |
| --- | ---: | ---: | ---: |
| `1` | `1` | `1` | `1` |
| `2` | `-1` | `1` | `-1` |
| `3` | `-1` | `-1` | `2` |
| `6` | `1` | `-1` | `-2` |

Each entry follows from the defining divisor sum. Averaging the row
products with weights `1/(2d)` and then applying the cycle denominator
matches every one of the author's 51 exact moment/contribution rows.
The complete rational sum matches the rescaled negative integer result.
There are 27 positive shapes and 24 negative shapes. Their positive
mass is strictly smaller than the absolute negative mass. The script
also checks all 50 chain edges at this target and the author/input
hashes. It writes only separate reviewer evidence.

No computation of the other part-size blocks or of a full catalogue
value was performed. The infinite-family conclusion comes from the
analytical proof reviewed next, not this replay.

## 4. The formal generating function is correct

Expanding the central coefficient first gives

\[
C_r(v)=\sum_c\binom r{2c}\binom{2c}c3^{r-2c}v^c.
\]

Summing in `r-2c` yields the stated binomial series and

\[
\mathcal C_v(t)=(1-6t+(9-4v)t^2)^{-1/2}.
\]

The branch equals one at zero. The offcentral recurrence follows
directly by taking the constant coefficient of
`(x^(-1)+3+vx)^(r+1)`: the two offcentral contributions are each
`vA_r`, as swapping positive and negative exponent counts shows.
It holds at `r=0` with `A_0=0` as well. Thus

\[
\mathcal A_v(t)=\frac{(1-3t)\mathcal C_v(t)-1}{2vt}
\]

is correct for `v!=0`. Its apparent zero singularity is removable:
the numerator starts at degree two. The even projection of
`3 A_12 + A_-24` has coefficient `N_r` at even indices and zero at
odd indices, including the zero constant coefficient.

## 5. The singularities establish the exact Taylor radius

For `v=-24`, the two roots are

\[
\zeta_\pm=(3\pm4i\sqrt6)/105,\qquad |\zeta_\pm|=1/\sqrt{105}=R.
\]

They are simple and nonzero. The numerator `1-3zeta` cannot vanish
there, so the inverse-square-root singularity in `A_-24` is genuine.
The subtraction of the analytic rational term in `A_v` cannot remove
it. At the same point, the reflected discriminant is `12zeta!=0`,
so the reflected `A_-24` is locally analytic.

The nearest `v=12` root has radius `R_+=1/(3+4sqrt(3))`, and
`105-(3+4sqrt(3))^2=24(2-sqrt(3))>0` proves `R<R_+` exactly.
Both `v=12` terms are therefore analytic throughout a larger disk.
At `zeta_+`, the even-projected series has only one singular term,
with nonzero factor `1/2`, so cancellation is impossible.

Every term is analytic for `|t|<R`; factoring the discriminants into
linear terms and using the binomial expansion establishes this
directly. The surviving boundary singularity then proves the radius
is exactly `R`, not merely at most `R`.

At the positive real point `R`, both negative-parameter discriminants
are nonzero, and the positive-parameter terms are analytic by the
strict radius comparison. A local square-root branch agrees with
the continuation from the origin along the real interval, since no
zero is crossed there. Thus the same Taylor germ extends analytically
to a neighborhood of the positive point `R`.

## 6. The eventual-nonnegative lemma is valid and sufficient

Subtracting finitely many initial coefficients preserves a finite
positive convergence radius and analyticity at its positive boundary.
For the resulting nonnegative-coefficient series, each derivative
sum increases to its value at `R`; agreement with the analytic
extension makes that limit finite. A convergent Taylor expansion
about `R`, evaluated at `R+epsilon`, has nonnegative terms.
Rearranging the double sum is therefore justified by monotone
partial sums and yields convergence of the original series at
`R+epsilon`, contradicting its radius. This establishes the lemma
without an unproved asymptotic or equidistribution premise.

The even-projected series has real coefficients, radius `R`, and the
analytic extension at the positive point `R` just checked. Its
coefficients cannot be eventually nonnegative. Infinitely many are
negative; the odd coefficients are identically zero, so infinitely
many even `N_r` are negative. The positive scaling from Section 1
proves the claimed infinite family of negative restricted blocks.

## Review limits

This is an independent ordinary proof and exact-arithmetic review,
not a Lean or other kernel receipt. It supplies no sign assertion
for the full cycle component or full catalogue coefficient, and no
literature novelty assessment. No author source, certificate, or
manifest was edited. No remote mutation, workflow, broad scan, or
unrelated project source was used.
