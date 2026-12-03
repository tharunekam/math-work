# Independent mathematical review of the logarithmic nonnegativity reduction

## Verdict and binding

**Pass for the exact finite reduction, the positive quadratic component, the universal strip of positive components, and the stated obstruction examples.** The approved report is `LOG_MOMENT_REDUCTION.md`, SHA256 `6fbc2791fe7355a791dbd7a049ad5f3facd587e774e6f16c4ae7950a03b0e17f`.

This is a mathematical argument review. It does not establish the remaining aggregate inequality, nonnegativity at every index, or the complete A086811 catalog conjunction. No Lean compilation or novelty determination was performed. The reviewer did not author or edit the report or its computational implementation.

One terminology defect was corrected before this binding: the negative quantity `K_(4,6)` is an **uncentered weighted cross moment**, not a centered covariance. The weights do not generally sum to one. The corrected report explicitly says so and retains the valid obstruction to entrywise nonnegative cross moments.

## 1. Normalization and the finite logarithmic formula

Write `P_n` for the product of primes at most `n`, `M_n=n*P_n`, and `S_n=prod_(p<=n)(1+1/p)`. The catalog conversion to `F_d+F_d^(-1)` is valid for `n>=2` and prime `q>n`: every prime divisor of `d|M_n` is at most `n`, so `q` is coprime to `d`, and `F_(dq)=F_d(X^q)/F_d(X)`. Terms of positive degree below `q` in the numerator vanish. The exceptional `F_1=1-X=-Phi_1` changes no coefficient of degree at least two.

Dividing the catalog expression by the positive number `n*prod_(p<=n)(p+1)` leaves exactly

\[
e_n=\frac1{2S_n}\sum_{d\mid M_n}\frac{[X^n](F_d+F_d^{-1})}{d}.
\]

There is no missing factor of `n`, two, or a prime product. This is a finite rational identity; no distributional limit is needed.

Expanding the formal logarithm gives `log F_d = -sum_(k>=1) c_d(k) X^k/k`, with `c_d(k)=sum_(a|gcd(d,k)) a*mu(d/a)`. Expanding the symmetric exponential removes odd powers. Grouping ordered `r`-tuples by multiplicities cancels the exponential's `r!` and produces exactly `z_lambda=prod_j j^(m_j)*m_j!`. Therefore the report's decomposition `e_n=sum_(even r>=2) Q_(r,n)` has the correct denominator and sign.

## 2. Independent derivation of the local factor

At a prime `p`, let `m` be the minimum part valuation and `s` the number of parts with larger valuation. Since the parts sum to `n`, `p^m` divides `n`. Thus `v_p(M_n)=v_p(n)+1 >= m+1`, and the finite divisor sum includes every nonzero local term. All larger exponents vanish because a minimum-valuation part contributes zero.

The exponent-zero term contributes `p/(p+1)`. For exponents `a=1,...,m`, all `r` Ramanujan values are `p^(a-1)*(p-1)`, giving

\[
\frac{(p-1)^r}{p+1}\sum_{t=0}^{m-1}p^{t(r-1)}.
\]

At exponent `m+1`, `r-s` factors are `-p^m` and `s` are `p^m*(p-1)`. Evenness of `r` makes the sign `(-1)^s`, giving the final term in the report's formula (6). Multiplicativity then proves (7). A prime dividing no part has local factor one, so the displayed product over the lcm's prime factors is exact.

This derivation also shows why the formulas are restricted to positive parts and even `r`; neither assumption is silently dropped.

## 3. Quadratic positivity and its lower bound

For two parts, unequal valuations give local numerator one after summing the geometric progression; equal valuations give `p^(m+1)+1`. All local factors are positive. The ordered-pair form includes the correct factor `1/2`, including the diagonal pair where the partition denominator contains `2!`.

Thus `Q_(2,n)>0` for every `n>=2`. At `n=2` the value is `1/2`. The explicit bound using the distinct ordered pairs `(1,n-1)` and `(n-1,1)` is valid for `n>=3`, as the corrected report states:

\[
Q_{2,n}\ge\frac1{(n-1)\prod_{p\mid n-1}(p+1)}.
\]

The reviewer checked that this is not misrepresented as a lower bound on the entire `e_n` while the remaining components are unresolved.

## 4. Why the strip theorem holds for every even cycle count

The statement is exactly: **even `r>=2`, `0<=e<=6`, and `n=r+e` imply `Q_(r,n)>0`.** It does not rely on truncated natural subtraction without the separate `n>=r` condition.

For `r>=4` and excess at most five, a local factor with even `s` is positive. With `m=0`, odd `s=1` or `p=2` also gives a positive numerator. Any remaining possibly negative factor needs `p>=3` and `s>=3`, forcing excess at least `s(p-1)>=6`. With `m>=1` and odd `s`, all parts are at least `p^m`, with at least one at least `p^(m+1)`, so `n>=2(r+1)>=r+6`. These exhaust the cases. Every local factor, hence every summand, is positive below excess six. A partition exists because `n>=r`.

At excess six, the non-one parts minus one form a partition of six. There are exactly eleven patterns, organized by their number `s` as `1,3,3,2,1,1` patterns for `s=1,...,6`. When a one is present, all local minimum valuations are zero, and their moments are independent of the even cycle count. The row coefficients divide by the multiplicity factorials for non-one parts; the remaining ones contribute exactly `1/(r-s)!`.

Independent arithmetic gives the six grouped coefficients

\[
\left(\frac1{56},\frac{79}{1440},\frac{89}{12960},
\frac5{288},\frac1{4608},\frac1{46080}\right),
\]

all positive. In particular the one negative generic row `(3,3,3)` is absorbed by the other two rows with `s=3`:

\[
1/240+1/96-5/648=89/12960>0.
\]

For even `r>=8`, every pattern has at least two ones, proving positivity for all such `r` at once. The only additional cases are `r=4` and `r=6`:

- At `r=4`, the all-even tuple `(2,2,2,4)` has true moment `-5/3`, instead of the generic moment one. Its denominator is 192, so the correction is `-1/72`. It changes the positive `s=4` total from `5/288` to `1/288`. The other no-one pattern `(2,2,3,3)` has minimum valuation zero at every prime and needs no correction.
- At `r=6`, the only no-one tuple is six twos. Its true moment is `35/3`, instead of one, so its correction is `1/4320>0`.

No further exceptions exist: a common odd prime in four parts would already give total at least 12, the all-even four-part partition of ten is unique, and six positive parts at least two summing to twelve must all equal two. The case `r=2` was proved separately for every index.

This is a complete universal proof, not extrapolation from sampled cycle counts. The stated corollary `e_n>0` for `2<=n<=10` follows because every component at those indices belongs to a proved case.

## 5. Obstructions and support-group formulas

The reviewer independently checked the moments `M(1,3,3,3)=-5/4` and `M(2,2,2,4)=-5/3`, the six cross-moment terms summing to `-17/216`, and the complete nine-partition value `Q_(4,10)=7393/181440`, with negative subtotal `-85/5184`. The corrected cross-moment terminology is essential; no probability normalization or centering is assumed.

The excess-seven negative group is also a universal grouping identity: its three non-one patterns have coefficients `1/4320`, `1/1152`, and `-5/3888`, summing to `-29/155520`. For every even `r>=6`, at least one one is present and the common factor is `1/(r-4)!`. This disproves positivity of groups with a fixed count of ones, while leaving positivity of the complete component open.

The ordinary-partition normalization was checked independently. Nonzero terms require the support ratio `L/G` to be squarefree. Writing the contributing divisor as `L*t`, squarefree `t` coprime to `L/G` changes all Möbius signs together, which leaves the symmetric two-sign coefficient unchanged. Summing `1/t` cancels exactly the other factors of `S_n`, leaving the report's `A_lambda(L)/(2G*prod_(p|L/G)(p+1))`.

For squarefree `R`, inclusion-exclusion imposing support gcd one and lcm `R` gives (19). With restricted parts `g | part | l`, rescaling leaves `D_(l/g)(X^g)` because the common Möbius sign is immaterial in the symmetric expression. Writing `l=g*h` gives coefficient `mu(R/h)` and the prescribed inner divisors. Removing the constant two excludes the empty support. The prime special case follows algebraically. The numerical sign-rule counterexamples were independently verified directly from signed-factor expansion while tracking support gcd/lcm: `[X^30]H_105=1` and `[X^33]H_210=-2`.

## 6. Remaining obligation and evidence limits

The positive component `P_n` and unresolved component `R_n` partition the even-cycle sum without omission or overlap. Hence `b(n,q)>=0` is equivalent to `R_n>=-P_n`. The report's explicit sufficient bound follows from `P_n>=Q_(2,n)` for `n>=3`; it is presented as an unproved obligation. Nothing in the strip proof implies all-index positivity for a fixed cycle count, or full nonnegativity at large indices.

The accompanying independent script imports none of the author's implementation. It checks the eleven row coefficients through unfactored finite divisor sums of arithmetic Ramanujan sums, the exceptional corrections, the explicit negative examples, and the support-group counterexamples using direct factor expansion. `EXACT_IDENTITY_RESULT.json` records a pass. These computations verify exact finite identities used by the argument; the universal claims were reviewed by the preceding reasoning.

The author's certificate source and output were inspected, including their normalization comparisons. Their wider finite surveys were not repeated, and no wider survey is needed for this verdict. The review does not independently adjudicate the current literature or novelty statements in the source section. No remote mutation was performed.
