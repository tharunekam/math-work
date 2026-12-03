# Independent review of the finite squarefree V-mixture obstruction

## Verdict and frozen binding

**PASS: the ordinary proof, the elementary eight-prime arithmetic
certificate, and the stated finite-mixture consequences are correct.**
No mathematical source correction is requested.

The approved theorem says that for every squarefree positive `L`
divisible by

\[
d_*=7\cdot13\cdot17\cdot23\cdot37\cdot43\cdot47\cdot53
=141013943161,
\]

the fixed rational series `V_L` has infinitely many positive and
infinitely many negative coefficients. Its period has the stated
quantitative negative-mass bound. This is not a result about the
stabilized growing-cutoff coefficient or the sign of the full
catalogue expression.

| Artifact | SHA-256 |
| --- | --- |
| Mathematical report | `7544a91ea0d53ab9d4a831e9689b1ea28ae91a9d6dc3a3abf7356687645fb01f` |
| Current manifest | `ec6d5eac923d7a9e0e96d45f469a0b4fc3c34a6e7d89f7363829ec86c075a300` |
| Author arithmetic source | `eceb80b4dc72642117eb971bc0c77dc6a04978d33b24f54c2094b5aafa1a23a6` |
| Author certificate | `06e8e9df9bb750b909cf30cec37b4c4dd22b196bcc3401e53f5ea17d169952da` |
| Independent arithmetic/binding replay | `8115fec58b953a9a49adeaeb12cebfe0602c7259fe2cec41ef71105a5b5f9156` |

The report and author code were read in full. All five current
manifest entries match their actual lengths and SHA-256 identities.
Both corrected input snapshots match their cited immutable Git blobs:
w07 `8f59cecca33508c9165bd4ac20875608c3406482` and w10
`c122a7dc9869613d92bfe1e3cecd7e3921570271`. The initial one-newline
packaging discrepancy was corrected by the author before this final
binding; its earlier files and manifest are archived. The mathematical
report, arithmetic source, and certificate did not change.

## 1. The mixture and necessary pole inequality

For squarefree `L`, the weights `1/(D(L)e)` sum to one. For a divisor
`e>1`, the individual term is a polynomial `Phi_e` when `mu(e)=-1`
and its reciprocal when `mu(e)=1`; the exceptional normalization is
`F_1=1/(1-x)`. All poles lie on the unit circle, so the series converge
absolutely on the open unit disk.

The radial inequality is valid for eventual nonnegativity. Subtracting
the finite initial polynomial leaves a power series with nonnegative
coefficients; its absolute value at `tz`, `|z|=1`, is bounded by its
value at `t`. Multiplication by `1-t` removes the subtracted polynomial
in the limit. Thus eventual nonnegativity would force the modulus of
every radial pole amplitude to be at most the amplitude at one.

Only the `e=1` term has a pole at one, giving amplitude `1/D(L)`.
For a primitive `d`th root `zeta` with `mu(d)=1`, only the divisor
term `e=d` has a pole there. A distinct cyclotomic polynomial has a
different root order, even if its index is a larger multiple of `d`.
Hence additional primes in `L` cannot introduce another pole that
cancels this one. The simple-root expansion gives exactly

\[
\lim_{t\uparrow1}(1-t)V_L(t\zeta)
=-\frac1{D(L)d\zeta\Phi_d'(\zeta)}.
\]

The normalization and the factor `d` are correct. Comparing amplitudes
therefore gives the necessary condition `d|Phi_d'(zeta)|>=1`.
It depends on `d` and `zeta`, not on the other prime divisors of `L`.
In particular, no parity assumption on the total number of prime
divisors of `L` is needed: only the selected divisor has `mu(d)=1`.

## 2. Primitive root and fifth-root character count

The eight named integers are distinct primes. Independent checking
needs only the possible prime factors `2,3,5,7`, because all eight
integers are at most 53. Four are congruent to two modulo five and
four to three. Their product is the displayed `d`, with `d=1 mod5`.
Thus

\[
k=(d-1)/5=28202788632,\qquad d-5k=1,
\]

which proves both integrality of `k` and `gcd(k,d)=1`. The constructed
root `exp(2pi i k/d)` is genuinely primitive.

Each selected prime is a quadratic nonresidue modulo five. Therefore
an even-cardinality subset product has residue `1` or `4`, and an
odd-cardinality product has residue `2` or `3`. Of all 256 subsets,
128 have each parity. Removing the full eight-prime product removes
one even divisor, leaving 127 positive-exponent and 128
negative-exponent factors in the derivative product.

The independent replay counted residue and parity classes by eight
updates in the finite multiplicative residue group, rather than by
importing the author's divisor enumeration. Among proper divisors,
the counts are 71 and 56 in even residues 1 and 4, and 64 each in
odd residues 2 and 3. These give precisely the stated 127/128 split.

Differentiating the unique zero factor `1-x^d` in the Möbius product
contributes a factor of magnitude `d`. All other factors are
nonzero at this primitive root. Since `mu(d)=1`, their exponents are
`mu(d/a)=mu(a)`. The derivative formula in the report is therefore
correct, including the proper-divisor restriction.

Let `A=2 sin(pi/5)` and `B=2 sin(2pi/5)`. The residue classification
assigns `A` to each positive-exponent factor and `B` to each
negative-exponent factor. The unperturbed derivative product is
exactly `d A^127/B^128=d A^(-1) gamma^(-128)`, where `gamma=B/A`.
Omitting the full divisor is essential for the remaining factor
`A^(-1)`; it has been handled correctly.

## 3. Trigonometric constants and the finite perturbation estimate

The elementary constants used in the proof have the required strict
bounds. Since `pi/5>pi/6` in the increasing range of sine, `A>1`.
Also `gamma=2cos(pi/5)=(1+sqrt(5))/2>8/5`.
For an algebraic check of the equality, set `theta=pi/5` and
`y=2cos(theta)`. The relation `cos(3theta)=-cos(2theta)` gives
`(y+2)(y^2-y-1)=0`; positivity of `y` selects the golden-ratio root.
The strict lower bound follows from `125>121`.

The estimate `pi<22/7` can be justified without a decimal input by

\[
\frac{22}{7}-\pi
=\int_0^1\frac{x^4(1-x)^4}{1+x^2}\,dx>0.
\]

Polynomial division verifies the equality, and the integrand is
strictly positive on the open interval. The chord bound
`|exp(it)-1|<=|t|` follows from the length of the unit-speed circular
arc, or directly by integrating its derivative.

For a proper divisor `a`, its complement `b=d/a` satisfies `b>=7`.
The exact phase perturbation is `2pi/(5b)`. The reverse triangle
inequality for the chord length, divided by its baseline `s_a>=A>1`,
therefore bounds the relative error strictly by

\[
u_b=\frac{44}{35b}<1.
\]

The complement map includes every divisor `b>1` exactly once. The
independent arithmetic check gives

\[
D(d)=\frac{29955391488}{20144849023},\qquad
S:=\sum_{b\mid d,\ b>1}u_b
=\frac{86332773692}{141013943161}<\frac23.
\]

For either exponent sign, the corresponding relative product factor
is at most `1/(1-u_b)`. The finite-product inequality
`product(1-u_b)>=1-sum(u_b)` is applicable because every `u_b` lies
between zero and one. Thus the full relative perturbation is bounded
above by

\[
\frac1{1-S}
=\frac{141013943161}{54681169469}<3.
\]

This establishes the uniform product bound without multiplying
floating-point sine approximations or assuming independent errors.

The two factors of `d` in the final expression are required: one
comes from the derivative and the other from the pole criterion.
Using `A>1` and `gamma>8/5` gives

\[
d|\Phi_d'(\zeta)|<3d^2(5/8)^{128}<1/2000.
\]

The replay independently checked the exact integer comparison
`8^128>6000*d^2*5^128`, its positive difference, and the resulting
rational upper bound against the author's certificate. There is no
trigonometric numerical approximation in that check.

## 4. Every squarefree multiple and both infinite signs

For every squarefree `L` divisible by `d`, the same primitive root
and unique divisor pole give an amplitude larger than `2000/D(L)`.
The amplitude at one is still `1/D(L)`. Hence eventual
nonnegativity is impossible for each such `L`, proving infinitely
many negative coefficients. Adjoining any further primes merely
changes the positive normalizer; it cannot cancel the selected pole.

Infinitely many positive coefficients follow as well. An eventually
nonpositive tail would have a nonpositive radial upper limit after
multiplication by `1-t`, whereas the actual limit is `1/D(L)>0`.
The periodic description below supplies the same conclusion directly.

This covers initial prime segments through any cutoff at least 53,
viewed as fixed rational series. It also covers squarefree multiples
that are not initial segments, including even multiples. All these
claims follow from the same pole calculation without additional
numerical witnesses.

## 5. Periodic tail and exact negative-mass conclusion

For a reciprocal term with `e>1` and `mu(e)=1`, the numerator
`(1-x^e)/Phi_e` is a polynomial of degree strictly smaller than `e`.
Its reciprocal series therefore repeats with period `e` from degree
zero. The `e=1` series has period one. Every polynomial term has
degree less than `L`. It follows that the coefficients from degree
`L` onward are exactly `L`-periodic.

Let `a_j=[x^(L+j)]V_L` for `0<=j<L`. Since the selected root has
order dividing `L`, the tail expression gives

\[
\lim_{t\uparrow1}(1-t)V_L(t\zeta)
=\frac1L\sum_{j=0}^{L-1}a_j\zeta^j.
\]

At one this is the period mean `1/D(L)`. At `zeta` its modulus is
`K/D(L)`, with `K=1/(d|Phi_d'(zeta)|)>2000`. The triangle inequality
and the positive mean then give, for the average negative mass `N`,

\[
\frac1L\sum_j|a_j|=\frac1{D(L)}+2N
\ge\frac K{D(L)},\qquad
N>\frac{1999}{2D(L)}.
\]

Thus at least one negative period entry is strictly below that
negative bound. For every surviving reciprocal term, both its
constant and linear coefficient are one, because `mu(e)=1`;
this includes `F_1`. Since `e|L`, the same holds at the corresponding
period residues zero and one. Polynomial terms have vanished there.
Consequently `a_0=a_1>0`, with precisely the formula in the report.
The negative index can therefore be taken in `L+2,...,2L-1`, and
the proof has not asserted or computed a particular smallest index.

The explicit positive entries `a_0,a_1` also repeat infinitely often,
confirming the positive-sign part of the theorem.

## 6. Prior mechanism and the growing-cutoff boundary

The same-repository w10 packet already established the primitive-root
Fourier/mean comparison and quantitative negative-mass argument for
an unrestricted symmetric divisor average. Its ten-prime derivative
certificate can itself be transported to a corresponding V-mixture
obstruction. The present report expressly acknowledges this and does
not claim the pole method as new. Its separately checked content is
the named eight-prime fifth-root construction, elementary rational
perturbation bound, and the stated V-mixture application. The older
certificate was not recomputed by this review.

The w07 input already defines the weighted V-mixture and proves the
repeated-one Euler grouping and stable-cutoff identity. Those inputs
are also credited rather than repackaged as new results.

Most importantly, a negative coefficient of a fixed `V_(P_N)` at
some degree `m` is not thereby a negative coefficient of `V_(P_m)`.
The latter may include additional primes that alter that coefficient.
The quantitative interval here is beyond the fixed modulus itself,
so it provides no sign result at the prescribed growing cutoff.
The original repeated-one block uses its own degree-compatible
cutoff, and the full catalogue coefficient includes complementary
Euler blocks as well. No implication crossing either boundary has
been asserted in the proof or this review.

## Review method and limits

The independent replay uses only the eight specified primes, a small
residue/parity convolution, and exact integer/rational comparisons.
It does not import the author code, enumerate cyclotomic coefficients,
scan a prime or degree range, rerun the ten-prime certificate, invoke
Lean, or mutate remote state. It binds the arithmetic; the analytic
steps were independently checked in the ordinary proof above.
All author mathematical files remain unchanged.
