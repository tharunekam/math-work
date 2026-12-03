# Independent review of the first-row prime recurrence

**PASS: ordinary identities, universal sign obstructions, and the stated eight-state arithmetic. No correction requested.**

Reviewer: `/root/coordinator_adapter`, a noncontributor to this derivation before its freeze. The reviewed report is `FIRST_ROW_PRIME_RECURRENCE.md`, SHA-256 `f7ec99b62fb8808b484740313466a2d371098e933f5ff4aaac963e57d5af1bed`; its author manifest is `54bfd757719b3627a4736ca5f4b7cdb1acfebdb58b37af4a3da7da3496de8d35`. I read the entire report, author checker and result, and the two bound predecessor reports. Frozen author and predecessor files were not changed.

## Coupled identities and actual-cutoff interpretation

Put `U=R_d^(-1/2)` and `V=R_d^(1/2)`, so the pointwise series are `A=U-V` and `B=(U+V)/2`. The exact squarefree prime-adjunction identity gives the two new half powers as `U(x)V(x^p)` and `V(x)U(x^p)`. Subtracting and adding them proves

\[
\mathcal A_{dp}=\mathcal A_d\mathcal B_d(x^p)-\mathcal B_d\mathcal A_d(x^p),\qquad
\mathcal B_{dp}=\mathcal B_d\mathcal B_d(x^p)-\tfrac14\mathcal A_d\mathcal A_d(x^p).
\]

The `1/4` coefficient in the second identity is necessary. Inserting the independent inclusion probabilities `p/(p+1)` and `1/(p+1)`, then removing the m=0 term, yields both coefficient recurrences exactly. The two factors in each summand are evaluated at the same core D; there is no factorization of their expectation into means.

Adding a prime larger than a coefficient degree changes neither half power at that degree. Consequently the first-row values use all relevant primes, and primes above the degree average out with their normalization intact. Since `g1=-1` and `gcd(1,n)=1`, there is no nontrivial odd dilation to omit in `A_(1,n)`. The full prime-two factor is `(2+(-1)^(n+1))/3`, positive for both parities, with no higher-two dilation because the first index is one. This establishes the claimed equivalence of odd and full first-row positivity, without extending it to other entries or anti-diagonal sums.

## Universal first and second substituted terms

The initial values `a0=0`, `a1=1`, `a2=1/2`, `beta0=1`, `beta1=0`, `beta2=1/8` hold for every odd core because its smallest possible selected prime is three. Thus the m=1 summand is `-beta_(n-p)/(p+1)`. At n=2p the m=2 summand is

\[
\frac{a_0\beta_2-\beta_0a_2}{p+1}=-\frac1{2(p+1)}.
\]

At n=2p+1 it is

\[
\frac{a_1\beta_2-\beta_1a_2}{p+1}=\frac1{8(p+1)}.
\]

For odd p>=3 these are the only terms besides m=1 at the two indicated degrees. These equalities are pointwise in the other selected primes, so they remain valid when every other relevant prime is averaged. They refer to coefficients in the substituted series, not to additional `p^2` dilation divisors in the completed first row.

For the B recurrence, the m=1 term vanishes at n=p and first becomes `-1/4` at n=p+1 before multiplying by `1/(p+1)`. This proves the report's excluded-prime/complete-coefficient relations for `beta_p` and `beta_(p+1)`, with the correct sign and normalization.

## Uniform conditional sign reversal

For the empty core, `A1=x/sqrt(1-x)` and `B1=(2-x)/(2sqrt(1-x))`. Hence `a_n(1)=c_n` and `beta_n(1)=(n-1)c_n/(2n)` for n>=1. Direct division gives

\[
\frac{\beta_{n+1}(1)}{\beta_n(1)}=\frac{n(2n-1)}{2(n^2-1)}\quad(n\ge2).
\]

The ratio is one at n=2 and strictly below one for n>2. Thus `beta_(p+1)(1)<=beta4(1)=15/128<1/8` for every odd prime p. Adding p to the empty core changes `a_p` by `-1` and changes `a_(2p+1)` by at least `1/128` in the opposite direction.

Conditioning every other relevant odd prime to be absent is a positive-probability event in a finite Bernoulli model. The remaining p-indicator has variance `p/(p+1)^2`. Since `g=-a`, its two increments have product `beta_(p+1)(1)-1/8<0`, giving exactly the conditional covariance in equation (14). This rules out a common coordinate-monotonicity direction for all these coefficient functions. It does not determine the sign of their unconditional means or completed entries.

## Independent degree-seven arithmetic and completion

I recomputed only the prescribed eight subsets of `{3,5,7}`, through degree seven. The independent checker forms the literal Euler product R, solves `H^2=R` coefficient by coefficient for the constant-one root H, and solves `H*K=1` for its reciprocal. It does not use the author's logarithmic recurrence or import author code.

All eight rows reproduce

\[
g_3=-3/8+I_3,\qquad
g_7=-231/1024-I_3/128+I_5/8+I_7.
\]

The second use of the prime-three factor is retained. Its contribution at degree seven cancels part of the first use, leaving `15/128-1/8=-1/128`; dropping it would reverse the covariance conclusion.

With independent indicator probabilities `1/4,1/6,1/8`, the only covariance term is

\[
-\frac1{128}\operatorname{Var}(I_3)=-\frac1{128}\frac14\frac34=-\frac3{2048}.
\]

The replay also matches `a3=1/8`, `a7=251/3072`, and `A_(3,7)=215/24576>0`, together with `beta4=7/128`, the excluded-three value `245/3072`, and the actual prime-three changes `-1/4` and `+1/512` at degrees three and seven.

Because `gcd(3,7)=1`, no odd higher-power term is missing. Both indices are odd, so the full prime-two factor for this product is one; the same is true for the two first-row factors. Hence the displayed negative covariance holds verbatim for the full completed Gamma kernel. Its kernel entry remains positive. This is compatible with a positive semidefinite covariance matrix and does not disprove entrywise nonnegativity.

## Mixed factors and the unproved budget

Reinstating a deleted factor `(1-x^e)^mu(e)` changes `R^(-1/2)` first at degree e by `mu(e)/2` and changes `R^(1/2)` there by `-mu(e)/2`. The background half powers have constant term one, so the change in A is exactly `mu(e)`. The factor is present precisely when every prime of e is selected, of probability `1/product_(p|e)(p+1)`. This proves the signed mixed-factor correction, including positive two-prime and negative three-prime cases. The comparison deletes only that factor; it is not the total response to adjoining the primes or the entire coefficient.

Finally, telescope the exact prime-extension recurrence in increasing prime order, using the distribution over the smaller primes at each step. The empty-core term is c_n. Separating m=1 gives equation (20), with empty inner sums interpreted as zero. Antisymmetry of `D_(r,s)` is immediate from its same-core definition. Decomposing each finite signed summand into its positive and negative parts proves that equation (21) is exactly equivalent to `a_n>=0` for positive n. No sign assumption on beta, independence of coefficient functions, or positivity of higher substituted terms enters this reduction.

The report does not establish the budget in general, prove or refute first-row nonnegativity, or settle full coefficient signs. The universal identities and obstructions are justified symbolically, not extrapolated from eight rows. This review adds no large computation, coefficient-range scan, Lean claim, novelty claim, or remote mutation.
