# A growing prime cutoff still leaves the sharp error exponent

This ordinary mathematical consequence makes the dependence on the congruence
modulus explicit. It strengthens the fixed-finite-set result without
interchanging its quantifiers. The cutoff below grows with the height, but is
much smaller than the range of prime factors needed to certify full governor
runs. No Lean or parent-conjecture verdict is asserted.

Write
\[
V_r(n)=v_r\binom{2n}{n},\qquad
W_L(n)=\prod_{j=0}^{L-1}(n-j).
\]
Fix \(L\ge3\), and define
\[
\lambda_2=\frac{1+\sqrt5}{2},\qquad
\lambda_p=\frac{h+\sqrt{h^2+4p}}2\quad(p=2h+1\text{ odd}),
\]
\[
\sigma_p=\log_p\lambda_p,\qquad
\sigma_L=\max_{\substack{p<L\\p\ {\rm prime}}}\sigma_p.
\]

All logarithms without a base in this note are natural logarithms.

## 1. Result

For \(X\ge3\), set the nondecreasing integer cutoff
\[
Y(X)=\max\!\left\{2,\
 \left\lfloor\frac{\log\log X}{4\log16}\right\rfloor\right\}.
\tag{1}
\]
Let \(R_L(X)\) count integers \(L\le n\le X\) such that

- every shifted factor \(n-j\), \(0\le j<L\), satisfies
  \[
  v_r(n-j)\le V_r(n-j)
  \quad\text{for every prime }r\le Y(X);
  \]
- window payment fails at some prime below \(L\):
  \[
  V_p(n)<v_p(W_L(n))
  \quad\text{for at least one prime }p<L.
  \]

Then
\[
\boxed{\qquad
 \lim_{X\to\infty}\frac{\log R_L(X)}{\log X}=\sigma_L.
 \qquad}
\tag{2}
\]
Equivalently, the residual error has size \(X^{\sigma_L+o(1)}\).
The proof gives an explicit lower bound of the form
\[
R_L(X)\ge K_L X^{\sigma_L}
                 \exp\!\left(-A_L\sqrt{\log X}\right)
\tag{3}
\]
for positive constants \(K_L,A_L\) and all sufficiently large \(X\).
It does not assert a uniform \(\Theta(X^{\sigma_L})\) bound for the growing
filter.

The lower-bound family can additionally be required to pay the whole window
at every prime at most \(Y(X)\), except for one fixed prime \(p<L\) where
it deliberately fails. It passes every individual shifted-factor test at
that prime as well.

The same exponent conclusion holds if each endpoint uses its own cutoff
\(Y(n)\), rather than the common height cutoff \(Y(X)\).

## 2. Uniform cost of the progression injection

Fix a prime \(p<L\), put
\[
\ell=\lfloor\log_p(L-1)\rfloor,\qquad E=2\ell+1,
\]
and use the family from the general fixed-filter theorem:
\[
\mathcal H_{L,p}
 =\{n=p^e q:e\ge E,\ q\ge1,\ p\nmid q,\ V_p(q)=e\}.
\tag{4}
\]
Every member passes all individual \(p\)-local governor tests in the window
and fails whole-window payment at \(p\). Its cube count satisfies
\[
\#\{n\in\mathcal H_{L,p}:n<p^d\}\ge c_{L,p}\lambda_p^d
\quad(d\ge d_{L,p}),
\tag{5}
\]
for constants \(0<c_{L,p}\le1\) and an integer \(d_{L,p}\).
These constants depend on \(L,p\) only. In particular they do not depend
on a later modulus, residue class, or prime cutoff.

The preceding theorem explicitly constructs, for every \(M\ge1\) with
\(\gcd(M,p)=1\) and every residue \(a\bmod M\), an injection
\[
\mathcal H_{L,p}\cap[1,p^d)
 \longrightarrow
 \{n\in\mathcal H_{L,p}:n<p^{d+B},\ n\equiv a\pmod M\}.
\tag{6}
\]
We can choose its digit penalty uniformly so that
\[
0\le B\le M^2.
\tag{7}
\]

For \(M\ge2\), a positive period \(T\) with \(p^T\equiv1\pmod M\)
can be chosen with \(T\le M-1\). This follows by considering the powers
of a unit in the finite group of invertible residues, whose size is at
most \(M-1\).

For odd \(p\), the reviewed construction uses
\[
B=1+T(M-1)\le1+(M-1)^2\le M^2.
\]
For \(p=2\), a coprime modulus other than one is odd and at least three;
the binary construction uses
\[
B=(T+1)(M-1)\le M(M-1)\le M^2.
\]
For \(M=1\), the identity map has \(B=0\). Thus (7) holds in every case.

Given \(X\) and \(M\), choose
\[
d=\lfloor\log_p(X+1)\rfloor-M^2.
\]
If \(d\ge d_{L,p}\), (6) maps the points counted in (5) to integers
strictly below \(p^{d+B}\le X+1\), hence at most \(X\).
Since \(\lambda_p>1\), we obtain the fully uniform estimate
\[
\boxed{\quad
\#\{n\in\mathcal H_{L,p}:n\le X,\ n\equiv a\pmod M\}
 \ge\frac{c_{L,p}}{\lambda_p}
       \lambda_p^{-M^2}(X+1)^{\sigma_p}.
\quad}
\tag{8}
\]
Its sufficient height condition is
\[
\lfloor\log_p(X+1)\rfloor-M^2\ge d_{L,p}.
\tag{9}
\]
The factor depending on \(M\) is displayed explicitly; it has not been
hidden inside a constant that is subsequently allowed to vary.

For example, any integer moduli \(M(X)\) coprime to \(p\) satisfying
\(M(X)^2=o(\log X)\) meet (9) eventually and retain at least
\(X^{\sigma_p-o(1)}\) points in every prescribed residue class.
The residue class may itself depend on \(X\), because (8) is uniform in \(a\).

## 3. An elementary bound for the forcing modulus

For every prime \(r\ne p\), use the reviewed forcing exponent
\[
a_r=\max\!\left(2\lfloor\log_r L\rfloor+1,\ v_r(L!)\right).
\tag{10}
\]
The congruence \(n\equiv-1\pmod{r^{a_r}}\) pays every individual
\(r\)-local shifted-factor test and the whole window at \(r\).

Define the fixed integer
\[
C_L=\prod_{\substack{r\le L\\r\ {\rm prime}}}r^{a_r}.
\tag{11}
\]
The expression in (10) is defined by the same formula for all primes
when constructing \(C_L\); including the prime \(p\) in this upper-bound
constant does not put it in the actual forcing modulus.

For an integer cutoff \(Y\ge2\), the actual modulus is
\[
M_Y=\prod_{\substack{r\le Y\\r\ {\rm prime}\\r\ne p}}r^{a_r}.
\tag{12}
\]
It is coprime to \(p\). When \(r>L\), formula (10) gives \(a_r=1\).
Consequently
\[
M_Y\le C_L\prod_{r\le Y,\ r\ {\rm prime}}r.
\tag{13}
\]

We need only the elementary primorial bound
\[
\prod_{r\le Y,\ r\ {\rm prime}}r\le16^Y.
\tag{14}
\]
Here is a self-contained proof. For each positive integer \(m\), every
prime \(m<r\le2m\) divides \(\binom{2m}{m}\): it occurs once in \((2m)!\)
and not in either copy of \(m!\). These distinct primes are pairwise
coprime, so
\[
\prod_{m<r\le2m}r\le\binom{2m}{m}\le4^m.
\]
The second inequality follows from the sum of the binomial coefficients
in row \(2m\). Choose \(k\) with \(Y\le2^k<2Y\).
Multiplying the bounds for \(m=2^i\), \(0\le i<k\), gives
\[
\prod_{r\le Y}r
 \le\prod_{r\le2^k}r
 \le4^{1+2+\cdots+2^{k-1}}
 =4^{2^k-1}<16^Y.
\]
All prime products here range over primes only. No prime-distribution
asymptotic is used.

Combining (13) and (14) yields
\[
M_Y^2\le C_L^2\,16^{2Y}.
\tag{15}
\]

## 4. Apply the genuinely growing cutoff

For all sufficiently large \(X\), the maximum with two in (1) is
inactive. Therefore
\[
16^{2Y(X)}
 \le\exp\!\left(\tfrac12\log\log X\right)
 =\sqrt{\log X}.
\]
It follows that
\[
M_{Y(X)}^2\le C_L^2\sqrt{\log X}=o(\log X).
\tag{16}
\]
In particular, condition (9) holds for all sufficiently large \(X\).

Apply (8) with this varying modulus and the residue \(-1\).
The resulting endpoints lie in \(\mathcal H_{L,p}\), pass every individual
test at primes at most \(Y(X)\) and at \(p\), pay the whole window at
all primes at most \(Y(X)\) other than \(p\), and fail the window test at \(p\).
Their number is at least
\[
\frac{c_{L,p}}{\lambda_p}
 X^{\sigma_p}
 \exp\!\left(-C_L^2\log(\lambda_p)\sqrt{\log X}\right).
\tag{17}
\]
The unrestricted \(p\)-window failure count is \(O_{L,p}(X^{\sigma_p})\),
so this filtered event has logarithmic exponent exactly \(\sigma_p\).

The set of primes below \(L\) is finite and nonempty. Choose one fixed
prime \(p_*\) attaining \(\sigma_L\). Estimate (17) for \(p_*\) is a lower
bound for \(R_L(X)\); the previously proved unrestricted small-prime
failure bound \(B_L(X)=O_L(X^{\sigma_L})\) is an upper bound. Thus
\[
\sigma_L-
 \frac{C_L^2\log\lambda_{p_*}}{\sqrt{\log X}}
 -\frac{\log(\lambda_{p_*}/c_{L,p_*})}{\log X}
\le \frac{\log R_L(X)}{\log X}
\le \sigma_L+O_L(1/\log X).
\]
This proves (2) and (3).

If the individual tests instead use \(Y(n)\), monotonicity gives
\(Y(n)\le Y(X)\) for \(n\le X\). Every endpoint passing the height cutoff
therefore passes its own endpoint cutoff. The pointwise-filtered error
count lies between \(R_L(X)\) and \(B_L(X)\), proving the same limit.

## 5. Scope of the strengthening

The fixed-filter theorem has not been applied with an unspecified changing
constant. Equations (7)–(9) isolate the modulus penalty, and (15)–(16)
show that this penalty is small enough for the particular varying cutoff.
That explicit argument is what permits the growing-set conclusion.

For width nineteen the exponent is still
\(\log_{17}(4+\sqrt{33})=0.8035785434\ldots\).
The new lower bound is \(X^{\sigma_{19}-o(1)}\); a fixed positive
\(\Theta\)-constant for the growing cutoff is not claimed.

This concerns failure at some prime below \(L\), not the set of all possible
full-window failures at unrestricted primes. Primes above the cutoff remain
uncontrolled. Even though \(Y(X)\to\infty\), it does so only on the scale
of \(\log\log X\), and the proof does not establish full governor runs.
The selected failure family also remains incompatible with an alignment
requiring \(p_*\mid n+1\), since its members are divisible by \(p_*^{E}\).

The constants in (3) may be large or small depending on \(L\). The estimate
is a universal asymptotic theorem, not a claim of a useful numerical search
threshold or of an explicit successful Erdős396 endpoint.

## Frozen source dependencies

- GENERAL_FINITE_PRIME_FILTER_SHARPNESS.md, SHA256
  40cb61e550efe589cd5baa9a0cfb7f56e6e38cf85898dcd39a1cabef0d23608a:
  the global families, cube lower bounds, two progression injections, and
  explicit forcing exponents.
- JOINT_CARRY_VALUATION_BOUND.md, SHA256
  030e3e1fe91b521e6de77f264c6e7125b6d0b0823e3951893051f1ace570b95b:
  the fixed-prime and total small-prime upper bounds and their exponents.
