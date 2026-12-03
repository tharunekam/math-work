# Independent review of the marked-one bridge

**Verdict: PASS. No correction is required.**

Reviewed `MARKED_ONE_BRIDGE.md`, SHA256 `885f212b9349236c9ea4cc3089fb2380fc3bf60037beb2e040fd7c18e9b71077`, and its manifest `35f9f24659fc6fd4e8e036738d9ed4992849ce90bb7cd37ccb962ef324967560`. Reviewer `/root/integrality_review` did not author or edit this bridge. The reviewer authored the separately reviewed fixed-excess and quadratic-bound inputs; the new derivative, normalization, and all-order interface are independently checked here.

## Marker and sign

The linear logarithmic coefficient is `-mu(d)`. Replacing it by `-mu(d)*u` changes the logarithm by `-mu(d)(u-1)x`, exactly as written. Differentiating `cosh(t*ell_d(x;u))-1` with respect to `u` therefore gives `-mu(d)*t*x*sinh(t*ell_d(x))` at `u=1`. The minus sign and both the `t` and `x` factors are required and present.

For even length `r`, all signs from the logarithmic coefficients cancel. Grouping ordered tuples gives the denominator `z_lambda`, with no additional `r!`. Differentiating `u^(m1)` at one marks the multiplicity `m1`, not merely the presence of a one. The append-one argument independently confirms this: the signed odd-order expansion carries a minus sign, and appending one multiplies the cycle denominator by `m1(nu)+1`, which is cancelled by the new marker. This is a bijection of partition shapes after removing one one in the reverse direction.

## Full and odd-prime normalization

Every nonzero marked summand has a one, so its Ramanujan product contains `mu(d)` and annihilates nonsquarefree divisors. At two only exponents zero and one remain. If `nu2` counts even parts, then `nu2` has the same parity as `n` because the total length is even. The full local factor is exactly `(2+(-1)^n)/3=alpha_n`. The other factors are the odd-divisor moment over `O_n`, with the source's distinct-prime normalizer. No factor of two or degree is omitted.

`O_n` includes every odd prime at most `n-1`, so the previously proved signed stabilization applies at degree `n-1`. It follows that `W_n=-alpha_n*tau_(n-1)`. When `k` is odd, `n=k+1` is even and `alpha_n=1`, giving `tau_k=-W_(k+1)`.

I independently fetched the stated w07 logarithmic input at the pinned same-repository commit and confirmed Git blob `9a7923b33cea52fc5e7e2dd0f355cbb2a6599c65`. Its logarithmic sign and full moment normalizer agree with the bridge. I also read the frozen prime-extension note and its existing independent review; this bridge uses its signed stabilization with the correct modulus coverage.

## Why the polynomial shift holds for every even r

A marked partition must have `s<=r-1` non-one parts. For all such patterns, the presence of a one makes the old even-moment weight `B_(delta,s)` valid, regardless of whether `r>delta`. Its contribution is exactly `B_(delta,s)/(r-s-1)!`.

At the nonnegative integer `r-1`, the falling factorial `(r-1)_s` vanishes for every `s>=r`, since one factor is zero. For `s<=r-1`, its quotient by `(r-1)!` is `1/(r-s-1)!`. Thus evaluating `P_delta(r-1)/(r-1)!` reproduces precisely the marked partition sum. The stratum `s=r` has no one and contributes zero before any local-moment formula is applied. Patterns `s>r` do not exist and likewise vanish. No factorial of a negative integer is introduced.

The extension `B_(0,0)=1`, `P_0=1` correctly gives the all-ones value `1/(r-1)!`. For `delta>0`, `B_(delta,0)=0`. The statement includes `r=2`, `r<delta`, and `r=delta` without hidden boundary corrections.

The bridge explicitly preserves the parity distinction: `B` comes from an original even length. Evaluating that same polynomial at the odd integer `r-1` is an algebraic operation; it is not an odd-cycle component. The existing step-two Newton certificates at even arguments cannot simply be reused at these odd arguments. A separate direct bound is supplied in the accompanying addendum.

## Quarter-defect substitution

Every prime in `m<p<=2m` is odd. Thus `k=2m-p` is odd and satisfies `1<=k<m`; the marked degree `k+1` is even and lies between two and `m`. The correction `tau_k/(p+1)` therefore becomes `-W_(k+1)/(p+1)` with the displayed minus sign. The source's smaller-modulus defect is unchanged.

At `m=1` the prime sum is empty. At `m=2`, the single correction is `-W_2/4=-1/4`, giving `3/8-1/4=1/8`. These cases agree with the source. A nonnegative marked sum would determine the direction of the prime-adjoining correction, but does not establish that the smaller-modulus defect dominates all such losses; the bridge correctly leaves that inequality open.

## Selected exact edge checks

The separate reviewer script uses direct arithmetic Ramanujan sums for marked moments and independently constructs the normalized Möbius products and inverses for the signed coefficient. At degrees 2, 3, and 10 it obtains respectively

| n | W_n | tau_(n-1) | alpha_n |
|---|---:|---:|---:|
| 2 | 1 | -1 | 1 |
| 3 | 1/6 | -1/2 | 1/3 |
| 10 | 7/48 | -7/48 | 1 |

It also checks the polynomial shift at `(r,delta)=(2,0),(4,0),(2,6),(4,6),(6,6),(4,7)`. These cover the zero-excess extension, arguments below and at the no-one boundary, and both degree parities. In particular, the unmarked excess-six boundary corrections disappear exactly after marking. The fixtures are narrowly selected checks of the reviewed identities, not a range scan or proof inferred from examples.

The fixture script explicitly supports the canonical publication layout, with shared inputs in `run/nonnegativity`, and the scratch layout, with shared inputs in `nonnegativity-research`. It selects exactly one of these two layouts, verifies all three imported arithmetic source hashes before import, and checks the actual imported module paths and hashes. The scratch arithmetic fixtures passed, and an isolated canonical-layout import check passed with the identical input hashes. `LAYOUT_CHECK_RESULT.json` records this check; no arithmetic range was extended.

The bridge proves identities only. No general marked-sum sign, universal quarter comparison, full catalogue nonnegativity, or kernel verification is claimed.
