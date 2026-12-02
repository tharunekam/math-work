# Independent audit of the conditional structured-filter exclusion

## Verdict and scope

The proposed exclusion is mathematically sound **conditional on the exact remaining hypotheses listed below**. Its window endpoints, norm degree, Fourier argument, and final recurrence argument can all be made precise. A subsequently authorized independent replay has now verified the deficient-period finite base and parity separation; see `near-period-base-audit.md` and the accompanying replay artifacts. No larger counterexample search, joint-rank finite-base replay, GitHub operation, or modification of the original research directories was performed.

This is a restricted result about filters of the form `D(x^4) U(x)` with `deg U <= 3`. It does not establish nonsingularity of arbitrary Hankel matrices. This audit is not a Lean verification.

The main items requiring correction or explicit supplementation are:

1. The common displacement does not follow merely by naming the duplicate-column theorem. The short overlap argument below supplies it in the large-degree range used here.
2. The dyadic-root classification needs a finite base for **deficiency five**, not merely the deficiency-one circulant classification in `circulants.md`. This dependency has now been independently verified by exact string enumeration for periods 16 through 31 and by a complete factor-coverage argument.
3. “All small d” needs a numerical cutoff. An all-shift scalar check through **Hankel order 63**, together with the stated assumptions, is sufficient. The analytic argument below handles normalized filter degree `d >= 63`.
4. The formula for `L` represents a number of complete blocks only when it is nonnegative. This is automatic in the large-degree range. A uniform small-degree formula would use `max(0, floor(...))`.
5. Rationality of the norm requires rational coefficients of `U` (or an explanation of normalization). Invariance under `x -> i x` alone gives a polynomial in `x^4`, not rational coefficients. This is harmless when `D,U` are rational, and the proof also works over the complex numbers without claiming rationality.

The outline's bounds `h <= 8` and “at least T - 35 zeroes” are valid but unnecessarily loose. Exact endpoint identities give a simpler proof.

## Files reviewed, identified by SHA-256

| File | SHA-256 |
|---|---|
| `/tmp/shallit-8d35-compute/structured_kernel_outline.md` | `0bc9c0f6e5dd32268b87be406a25aed19d681bb359f5a4532347cbbac8b75f99` |
| `/tmp/shallit-8d35-structure/joint-classification.md` | `2eb920bf04518fc59aeee72261dfbc8077b8cfc1d4ad15004d2f723bf95f1170` |
| `/tmp/shallit-8d35-compute/circulants.md` | `293509e88cdf2206b927c1d0f0b94e2522a90695214da53e5a9813729b7716c7` |

These hashes describe the exact snapshots read. The infinite proof of the joint theorem, its finite rank base, the overlap automaton calculation, and the scalar finite check are outside this audit's validation claim. The deficient-period finite base and the even/odd length-four separation are now within the validation claim; their source and output hashes are bound in `near-period-base-audit.md` and `near-period-replay.json`.

## A faithful conditional theorem

Let `f` be the zero-indexed fixed point beginning with 1 of

`mu(1)=12, mu(2)=23, mu(3)=14, mu(4)=32`.

Let `v(t)=e_{f(t)}` be its four-dimensional letter-indicator sequence. Assume:

**O. Overlap-freeness.** For every positive integer `q`, no equality

`f(t+i)=f(t+q+i), 0 <= i <= q`

holds at any `t >= 0`.

**J. Joint duplicate classification.** For every width `e >= 10`, every `L >= e-5`, and every starting index, the kernel of the joint indicator matrix on `L` rows and offsets `0,...,e` is spanned by differences of literally equal columns. This is the theorem being independently audited elsewhere. Its proof is assumed here, not supplied.

The following finite input is **independently verified**, rather than an outstanding assumption:

**P. Deficient-period finite base and parity separation.** The complete even-start and odd-start length-four factor sets have respectively nine and thirteen members and are disjoint. For each `16 <= q < 32`, every factor of length `2q-5` having period `q` has `q=16`, and its first sixteen letters form a cyclic rotation of `mu^4(2)`. Exact enumeration of the nine legal `mu^6(pair)` blocks at all offsets `0,...,63` gives six such factors at `q=16` and none otherwise. The six roots are rotations by offsets `0,...,5` of `2314123212231423`. The proof of complete factor coverage and the independently replayed source/output hashes are in `near-period-base-audit.md`.

Then no nonzero normalized filter

`Q(x)=D(x^4) U(x), deg D=s, deg U=r <= 3, d=4s+r >= 63, Q(0) != 0`

can satisfy

`Q(S) f(t)=0 for every t=k,...,k+d`,

at any `k >= 0`. Here `S` is the forward shift and coefficients may be rational. The same proof works with complex coefficients: the kernel description in J extends by scalars, and rationality of the norm is then unnecessary.

If, in addition, all scalar Hankel matrices `H(k,n)` are nonsingular for every `k >= 0` and `1 <= n <= 63`, the degree restriction `d >= 63` can be removed. This finite hypothesis is sufficient; it is not asserted to have been independently verified in this audit.

The cyclic nonvanishing required in the proof follows from the algebra in `circulants.md`; a review of that part appears below. It does not require the generalized deficient-period classification to be assumed a second time.

## 1. Normalization, the norm, and multiplication of filters

Nonzero constant and leading coefficients of `Q` imply `D(0) U(0) != 0`. Thus both factors have nonzero constant terms. Put

`C(x)=U(-x) U(ix) U(-ix)`

and define `N` by

`N(x^4)=U(x) C(x)=product_{zeta^4=1} U(zeta x)`.

The product is invariant under `x -> i x`, hence only powers divisible by four occur. It has degree exactly `4r`, with constant term `U(0)^4` and leading coefficient `(-1)^r lc(U)^4`. Therefore `deg N=r` exactly, including `r=0`. If `U` is rational, complex conjugation fixes the product and all its coefficients are rational. The same is true of `C`.

If only rationality of `Q` is stated but a factorization of this shape exists over the complex numbers, rational factors can be chosen after normalization. Indeed, with `d_0=D(0)` and `u_0=U(0)`, replace `D` by `D/d_0` and `U` by `d_0 U`. The coefficients of the latter are the first four coefficients of `Q`; the coefficients of the former are `Q_{4j}/Q_0`. All are rational. This uses `deg U <= 3` and `Q_0 != 0`.

Because `deg C=3r`, multiplying the relation by `C(S)` gives

`p(S^4) f(t)=0,  k <= t <= k+d-3r`,

where `p(y)=D(y)N(y)` has degree

`e=s+r`, and `d=4e-3r`.

There are exactly `W=d-3r+1=4s-2r+1=4e-6r+1` retained scalar rows. The right endpoint is inclusive; it is not `k+d-3r+1`.

For `r=0`, the multiplier and norm are nonzero constants. There is no loss of rows and no exceptional division by a polynomial of positive degree.

## 2. Complete blocks, all starting residues, and exact endpoints

Write

`b=4 ceil(k/4)-k`, `g=k+b`,

and set

`L=floor((d-3r+1-b)/4)`.

In the large-degree range, this is a positive integer. Define the leftover row count

`a=d-3r+1-b-4L`, so `0 <= a <= 3`.

The aligned scalar rows form the blocks beginning at `g,g+4,...,g+4(L-1)`. The four numerical words

`mu^2(1)=1223`, `mu^2(2)=2314`, `mu^2(3)=1232`, `mu^2(4)=1423`

give an invertible four-by-four matrix, with determinant of absolute value 10. Hence `p(S)v=0` on the `L` consecutive macro-indices beginning at `g/4`.

Here is the exact deficit `delta=e-L`, indexed by every possible residue of `k`:

| `r=deg U` | `k mod 4 = 0` | `k mod 4 = 1` | `k mod 4 = 2` | `k mod 4 = 3` |
|---:|---:|---:|---:|---:|
| 0 | 0 | 1 | 1 | 0 |
| 1 | 2 | 2 | 2 | 2 |
| 2 | 3 | 4 | 4 | 3 |
| 3 | 5 | 5 | 5 | 5 |

Thus `L >= e-5`; the outline's deficits relative to `e+1`, namely at most `2,3,5,6`, are correct.

For reference, `(b,a)` for `k mod 4 = 0,1,2,3` is:

| Parity of `r` | Corresponding `(b,a)` pairs |
|---|---|
| `r=0` or `2` | `(0,1), (3,2), (2,3), (1,0)` |
| `r=1` or `3` | `(0,3), (3,0), (2,1), (1,2)` |

No starting-index residue is omitted, including `k=0`.

## 3. The common displacement and endpoint duplicates

Assume `e >= 10` and `e > 3 delta`. By J, `p` is a combination of literal duplicate-column differences. A duplicate at offsets `j` and `j+tau` satisfies

`L <= tau <= e`, `0 <= j <= e-tau <= delta`,

where the lower bound on `tau` follows from O.

Suppose there are duplicates with different positive displacements `tau` and `nu`. Their equality intervals have starts at most `delta` apart, so their intersection has at least

`L-delta=e-2delta > delta >= |tau-nu|`

positions. On that intersection, `f(t+tau)=f(t+nu)`. This violates O. Thus every duplicate has one common positive displacement `tau`, and

`p(y)=(1-y^tau)V(y)`.

Let `u=deg V=e-tau`. Since `p` has nonzero endpoints, so does `V`. The coefficient at offset zero requires a true duplicate beginning at offset zero; the top coefficient requires one beginning at offset `u`. Their length-`L` equality intervals overlap or touch, since `u <= delta < L`. Their union gives the single equality

`v(alpha+j)=v(alpha+tau+j), 0 <= j < L+u`,

where `alpha=g/4`.

By O, `L+u <= tau`. Consequently

`2u <= e-L=delta <= 5`, so `u <= 2`,

and

`epsilon=tau-L-u=delta-2u`, with `0 <= epsilon <= 5`.

This is the missing explicit justification of the outline's “overlap consequence.” No additional classification of general scalar kernels is used.

The thresholds guaranteeing both the common-period argument and `tau >= 16` are:

| `r` | Sufficient `e` | Equivalent minimum `d` in this residue |
|---:|---:|---:|
| 0 | 16 | 64 |
| 1 | 17 | 65 |
| 2 | 18 | 66 |
| 3 | 18 | 63 |

Since `d mod 4 = r`, every integer `d >= 63` meets its row of this table. This establishes the promised finite cutoff without needing to replay any small-case computation.

## 4. Deficient-period descent and the verified finite base

The common equality produces a macro-word of length `2tau-epsilon` and period `tau`. For `tau >= 32`, its equality length is at least `tau-5 >= 27`, so the disjoint even/odd length-four factor sets exclude odd `tau`.

Write `tau=2q`. For a macro-word beginning at an even position `2t`, complete substituted-letter comparisons yield a parent equality at gap `q` of length

`q-ceil(epsilon/2)`.

Its initial period word is `V=f(t)...f(t+q-1)`, and the original period word is exactly `mu(V)`.

For a macro-word beginning at an odd position `2t+1`, the complete pairs begin at `2t+2`, and the parent equality at gap `q` has length

`q-ceil((epsilon+1)/2)`.

Take `V=f(t+1)...f(t+q)`. The initial scalar comparison identifies the final letter of `mu(f(t))` with the final letter of `mu(f(t+q))`. Therefore the original period word is the right rotation by one place of `mu(V)`.

Both new deficiencies are at most three, hence at most five. The parent indices are nonnegative in both parity cases. Repeating this descent reaches a period in `[16,31]`; verified finite input P then forces that period to be sixteen and its root to be a rotation of `mu^4(2)`. Uniform substitution preserves cyclic rotations, so

`tau=2^m`, and the period word is cyclically equivalent to `mu^m(2)`.

The finite input was independently replayed using the nine legal adjacent pairs, their `mu^6` images, and starts `0,...,63`: the sufficient minimal length `2q-5` is at most 57 for `q<32`, so every such factor lies in one adjacent-block image. The replay reproduces all sixteen original log rows byte-for-byte and verifies exactly six accepted factors at period sixteen, with full words and occurrence witnesses. Any factor at deficiency smaller than five has a prefix of this checked length with the same first period word, so no separate additional scan is needed.

The older circulant classification alone is insufficient: it concerns equality length `q-1`, whereas this proof requires equality lengths down to `q-5` before descent. This dependency must remain explicit.

## 5. Lifting and the exact scalar zero window

Put `T=4tau`. Applying `mu^2` to the known macro-word gives a scalar segment with period `T`, with a period word `B` cyclically equivalent to `mu^(m+2)(2)`. Its interval is

`K=[g, g+2T-4epsilon-1]`.

Since `2tau-epsilon=e+L` and `4e=d+3r`, the same interval has the exact simpler form

`K=[k+b, k+2d-a]`.

Thus the periodic segment omits at most three letters at each end of the original input word `[k,k+2d]`.

Let `b_t` be the doubly infinite `T`-periodic sequence agreeing with `f` on `K`. For every

`k+b <= t <= k+d-a`,

the whole filter input interval `[t,t+d]` lies in `K` and the original kernel relation applies. Therefore

`Q(S)b_t=0`

on exactly `d+1-a-b` consecutive certified positions. This is at least `d-5`, and hence at least 58 in the large-degree range.

Writing `d=T+h`, one has `h=4u-3r`. The outline's coarse range `-9 <= h <= 8` is valid. The actual possibilities are tighter:

| `r` | Possible `h` |
|---:|---|
| 0 | `0` |
| 1 | `-3, 1` |
| 2 | `-6, -2, 2` (the last requires `k mod 4` equal to 1 or 2) |
| 3 | `-9, -5, -1` |

The exact certified zero counts are also consistent with the outline's weaker `T-35` bound. That bound introduces no mathematical gap.

## 6. Cyclic nonvanishing and the Fourier/Vandermonde step

The algebraic nonvanishing proof in `circulants.md` applies to `B` without requiring its separate small-period classification.

For clarity, the proof uses the following facts. The coefficient vectors of the four `mu^j(a)` words are linearly independent for `j>=2`; the base is the determinant of absolute value 10 above, and the substitution's left and right halves preserve independence. At a primitive `2^s`-th root of unity, the coefficient polynomial of `mu^M(2)` reduces to a signed half-block combination determined by the nonnegative count vector `r` of `mu^(M-s)(2)`.

For `s>=3`, zero evaluation would force

`(r1+r3, r2-r1-r4, r4-r2, -r3)=0`,

and therefore `r=(0,t,0,t)`. For `s=2`, the two scalar coefficient equations impose the same condition. The count vector for exponent zero is `(0,1,0,0)`, and every positive iterate contains a 1 or a 3, so the condition never holds.

For `s=1`, the evaluation is `-r1-r2-3r3+r4`. The count vectors at exponents zero, one, and two give respectively `-1,-4,-4`; thereafter all count vectors are `2^(h-3)(2,3,2,1)`, giving `-10*2^(h-3)`. At the root 1, positivity suffices. Thus the cyclic convolution matrix of `B` is invertible. Rotating `B` multiplies Fourier coefficients by nonzero units, so the conclusion is phase-independent.

At any `T`-th root of unity `zeta`,

`p(zeta^4)=(1-zeta^T)V(zeta^4)=0`.

Since `p=D N`, if `Q(zeta)=D(zeta^4)U(zeta)` is nonzero, then `N(zeta^4)=0`. The polynomial `N(x^4)` has degree `4r`, so there are at most `4r <= 12` distinct possible Fourier frequencies at which `Q(S)b` can be supported.

Repeated roots of `U` or `N`, and common factors of `D` and `N`, cause no problem: the bound concerns distinct roots among the simple roots of `x^T-1`. A zero root of the norm would not be a root of unity in any event; normalization already excludes it here.

A sequence of the form `sum_{j=1}^m c_j zeta_j^t` with distinct nonzero `zeta_j` is determined by any `m` consecutive values: the associated matrix is a Vandermonde matrix times invertible diagonal factors. Thus `m` consecutive zeroes force every coefficient to vanish. Here `m<=12`, whereas at least 58 consecutive zeroes are known. For `r=0`, the possible Fourier support is empty and the same conclusion follows immediately without using any zero samples.

Consequently `Q(S)b` vanishes identically. Since every Fourier coefficient of `B` is nonzero, `Q(zeta)=0` at every `T`-th root of unity. Characteristic zero makes `x^T-1` squarefree, so

`x^T-1` divides `Q(x)`.

There is no multiplicity gap in this step.

## 7. Recurrence propagation and the final overlap

If `h=d-T<0`, divisibility is impossible and the proof is complete.

Otherwise write

`Q(x)=(x^T-1)G(x)`, `deg G=h`.

The constant and leading coefficients of `G` are nonzero because those of `Q` are nonzero. Define

`delta_t=f(t+T)-f(t)`.

The original scalar relation is precisely

`G(S)delta_t=0, k <= t <= k+d`.

Its full input interval is

`J=[k,k+d+h]=[k,k+2d-T]`.

The periodicity on `K` already gives zeroes on

`[k+b,k+d+h-a]`,

which is `J` with at most three positions removed at each end. Its length is `d+h+1-a-b >= d+h-5`. For `d>=63` and `h>=1`, this is certainly at least `h`.

Any `h` consecutive zeroes inside `J` propagate throughout `J`: the nonzero leading coefficient gives each next value to the right, and the nonzero constant coefficient gives each next value to the left. Every required recurrence row stays inside `[k,k+d]`. This remains true if the initial zero block touches an endpoint of `J`.

If `h=0`, `G` is a nonzero constant, so the original relation directly states `delta_t=0` for all `t` in `J=[k,k+d]`; no zero-length propagation convention is needed.

Thus `delta_t=0` for every `t=k,...,k+2d-T`. Equivalently, the whole word `[k,k+2d]`, of length `2d+1`, has period `T`. Since `d>=T`, its first `2T+1` letters form an overlap, contrary to O. This last contradiction has the correct inclusive endpoint: there are at least `T+1` comparisons at displacement `T`, not merely `T`.

## 8. Small degrees, powers of x, and relation to a Hankel kernel

A degree-zero nonzero filter cannot annihilate even one row, because all letters of `f` are positive. Other degrees below 63 are covered by the explicitly stated all-shift finite hypothesis through Hankel order 63.

For a kernel vector of a larger Hankel matrix, remove leading zero coefficients and translate the starting index forward by the same amount. Retain the first `d+1` available rows for the resulting degree-`d` polynomial. This produces exactly the normalized relation used above, at a nonnegative starting index.

If a proposed factorization has powers of `x` in its factors, removing the initial power of `x` preserves the shape: divide `D` by its power of `y` and `U` by its power of `x`. The remaining `U` still has degree at most three. The symbols `s,r,d` in this proof must refer to these normalized factors, not their pre-trimming degrees.

No step assumes that roots of the factors are simple, that `D` and `U` are coprime, or that the starting index belongs to a special parity class. No conclusion is drawn about kernel polynomials outside this factorization class.

## Recommended edit to the original outline

Retain its conditional status with respect to O, J, and the separately reviewed small scalar check. State the now-verified deficiency-five input P with its replay certificate; give the common-displacement argument with `e>3(e-L)`; state the sufficient small-case cutoff `n<=63`; replace the loose scalar-window sentence by `K=[k+b,k+2d-a]` and the exact certified output interval `[k+b,k+d-a]`; and state the recurrence seed interval `[k+b,k+d+h-a]`. These edits make the restricted proof reviewable without changing its mathematical strategy.
