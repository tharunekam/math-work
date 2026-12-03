# Fixed finite prime filters preserve the sharp failure exponent at every width

This extends the preceding width-nineteen result to every fixed width
\(L\ge3\), every prime \(p<L\), and every fixed finite set of selected
primes. The binary case requires a new congruence construction: a fixed
increase in the quotient's carry count is matched by the same increase
in the endpoint's exact binary valuation.

The result is an ordinary mathematical theorem. The earlier four notes,
their reviews, and the nineteen checked formal helpers remain unchanged.
No all-prime governor run or successful whole-window endpoint is asserted.

## 1. Statements and quantifiers

For a prime \(p\) and positive integer \(m\), put
\[
C(m)=\binom{2m}{m},\qquad V_p(m)=v_p(C(m)),\qquad
W_L(n)=\prod_{j=0}^{L-1}(n-j)\quad(n\ge L).
\]
Use the already established growth constants
\[
\lambda_2=\frac{1+\sqrt5}{2},\qquad
\lambda_p=\frac{h+\sqrt{h^2+4p}}2\quad(p=2h+1\text{ odd}),
\]
\[
\sigma_p=\log_p\lambda_p,\qquad
\sigma_L=\max_{\substack{p<L\\p\text{ prime}}}\sigma_p.
\]
The maximum exists because \(L\ge3\) and hence the finite indexing set
contains the prime two. No assertion about which prime maximizes this
quantity is needed for general \(L\).

**Fixed-prime theorem.** Fix \(L\ge3\), a prime \(p<L\), and a finite
set \(S\) of primes. The number of integers \(L\le n\le X\) satisfying
all three conditions below is
\(\Theta_{L,p,S}(X^{\sigma_p})\):

1. Every shifted factor passes its individual local governor test at
   every selected prime, including \(p\):
   \[
   v_r(n-j)\le V_r(n-j)
   \quad(0\le j<L,\ r\in S\cup\{p\}).
   \]
2. The whole window is paid at every selected prime other than \(p\):
   \[
   v_r(W_L(n))\le V_r(n)\quad(r\in S\setminus\{p\}).
   \]
3. Whole-window payment fails at \(p\):
   \[
   V_p(n)<v_p(W_L(n)).
   \]

The set \(S\) may contain \(p\); its individual tests are still paid,
while its whole-window test intentionally fails.

**Sharp exponent after finite filtering.** Define
\[
\begin{split}
B_{L,S}^{\mathrm{ind}}(X)=\#\{L\le n\le X:\;&
 v_r(n-j)\le V_r(n-j)\quad(r\in S,\ 0\le j<L),\\
&\exists\text{ prime }p<L:
     V_p(n)<v_p(W_L(n))\}.
\end{split}
\]
Then
\[
B_{L,S}^{\mathrm{ind}}(X)=\Theta_{L,S}(X^{\sigma_L}).
\tag{1}
\]
Thus imposing every individual governor test at any fixed finite set
of primes preserves the sharp exponent of the small-prime window error.
The failure prime in this definition is explicitly restricted to \(p<L\),
as in the reviewed governor-transfer error bound.

All parameters \(L,p,S\) are fixed before \(X\to\infty\). The positive
constants and the threshold implicit in each \(\Theta\)-statement may
depend on these fixed parameters.

## 2. An equality-payment family for any chosen prime below the width

Fix \(L\ge3\) and prime \(p<L\). Define integers
\[
\ell=\lfloor\log_p(L-1)\rfloor,\qquad
k=\ell+1,\qquad E=k+\ell=2\ell+1.
\tag{2}
\]
Then \(\ell\ge1\), \(p^k>L-1\), and \(E\ge k\). Consider the global
family
\[
\mathcal H_{p,E}
=\{n=p^e q:\ e\ge E,\ q\ge1,\ p\nmid q,\ V_p(q)=e\}.
\tag{3}
\]
Its definition is independent of an ambient digit length. Every member
is at least \(p^E\ge p^k>L-1\), so all window factors are positive.

Multiplication by a power of \(p\) adds no carry. Equivalently, the
checked boundary identity at offset zero gives
\[
v_p(n)=e=V_p(n).
\tag{4}
\]
For \(1\le j<L\), one has \(v_p(j)\le\ell<e\), and therefore
\[
v_p(n-j)=v_p(j).
\tag{5}
\]
Summing the exact term valuations yields
\[
v_p(W_L(n))=e+v_p((L-1)!)>e=V_p(n).
\tag{6}
\]
The strict inequality uses \(p<L\): at least one factor of \((L-1)!\)
is divisible by \(p\).

Every individual shifted \(p\)-test nevertheless holds. For \(j\ge1\),
write the low block of \(n-j\) as
\[
p^e-j=(p^{e-k}-1)p^k+(p^k-j).
\tag{7}
\]
Its digits at positions \(k,\ldots,e-1\) are all \(p-1\). Each of those
\(e-k\) digits produces an outgoing carry on doubling, for every prime
including two, regardless of its incoming carry. Also
\[
n-j=p^e(q-1)+(p^e-j),\qquad 0<p^e-j<p^e.
\]
The checked block identity has nonnegative additional terms, so
\[
V_p(n-j)\ge V_p(p^e-j)\ge e-k\ge\ell\ge v_p(n-j).
\tag{8}
\]
The case \(j=0\) is the equality (4). Equations (6) and (8) prove the
local properties required at the deliberately failing prime.

## 3. Exact ambient counting and removal of bounded carry counts

Retain the padded-word convention of the reviewed joint-count theorem.
Let \(U_p(t,e)\) be the number of positive \(p\)-units \(q<p^t\), padded
to exactly \(t\) base-\(p\) digits, for which \(V_p(q)=e\). Set this
number to zero when \(t<1\) or \(e<0\). Let \(a_p(d)\) count all such
padded words whose length plus carry count is exactly \(d\).

The already proved generating functions are
\[
\sum_{d\ge0}a_p(d)x^d
=\frac{hx(1+2x)}{1-hx-px^2}\quad(p=2h+1),
\qquad
\sum_{d\ge0}a_2(d)x^d=\frac{x^2}{1-x-x^2}.
\tag{9}
\]
Their positive coefficient recurrences give
\[
a_p(d)=\Theta_p(\lambda_p^d)
\quad\text{as }d\to\infty.
\tag{10}
\]
These are padded-word counts, not canonical-representation counts.

For a fixed ambient cube \(1\le n<p^d\), an endpoint in (3) has
\(t=d-e\ge1\), \(p\nmid q\), and \(t+V_p(q)=t+e=d\).
Conversely each padded unit word of cost \(d\) and carry count \(e\ge E\)
recovers the unique endpoint \(n=p^{d-t}q\). Consequently
\[
\#\bigl(\mathcal H_{p,E}\cap[1,p^d)\bigr)
=a_p(d)-\sum_{e=0}^{E-1}U_p(d-e,e).
\tag{11}
\]
The zero convention covers all small values of \(d\) in this identity.

For odd \(p=2h+1\), prescribe the outgoing carry pattern of a word of
length \(t\), with exactly \(e\) outgoing carries. There are at most
\(\binom te\) patterns. The incoming carry at each position is fixed by
the preceding outgoing carry, and at most \(h+1\) choices of its digit
give the prescribed transition. The first, nonzero digit has at most
this many choices too. Hence
\[
U_p(t,e)\le\binom te(h+1)^t.
\tag{12}
\]
For each fixed \(E\), the sum removed in (11) is therefore
\(O_{p,E}(d^{E-1}(h+1)^d)\). Since \(\lambda_p>h+1\), this is
\(o(\lambda_p^d)\).

For \(p=2\), the carry count of a positive integer is its number of
one-bits. The lowest digit of a unit word is one, so for valid \(t,e\)
\[
U_2(t,e)=\binom{t-1}{e-1}\quad(1\le e\le t),
\tag{13}
\]
and it is zero at \(e=0\). Removing finitely many carry counts gives
only \(O_E(d^{E-1})=o(\lambda_2^d)\). Thus (11) proves, for every prime,
\[
\#\bigl(\mathcal H_{p,E}\cap[1,p^d)\bigr)
=\Theta_{p,E}(\lambda_p^d).
\tag{14}
\]
Because (3) is a fixed global family, monotonicity between consecutive
powers of \(p\) then gives the arbitrary-height statement
\[
\#\bigl(\mathcal H_{p,E}\cap[1,X]\bigr)
=\Theta_{p,E}(X^{\sigma_p}).
\tag{15}
\]

## 4. Every fixed progression coprime to an odd chosen prime

Fix an odd prime \(p\), an integer \(M\ge2\) with \(\gcd(p,M)=1\),
and a residue \(a\bmod M\). Choose an integer \(T\ge1\) such that
\(p^T\equiv1\pmod M\); existence follows from the finite group of units
modulo \(M\). For \(0\le\rho<M\), put
\[
b_\rho=p\sum_{i=0}^{\rho-1}p^{Ti},
\qquad B=1+T(M-1).
\tag{16}
\]
The occupied digit positions are distinct and positive. Therefore
\[
b_\rho\equiv p\rho\pmod M,\quad
0\le b_\rho<p^B,\quad
V_p(b_\rho)=0,\quad v_p(2b_\rho+1)=0.
\tag{17}
\]
The last two identities hold also for \(b_0=0\), with \(V_p(0)=0\).
For every other representative, its digits are zero or one and its units
digit is zero. The zero units digit is essential for a uniform argument
at \(p=3\): it absorbs any carry arriving from the lower block, while
\(2b_\rho+1\equiv1\pmod p\).

For \(t\ge1\) and \(0\le q<p^t\), the checked block identity gives
\[
V_p(q+p^t b_\rho)
=V_p(q)+V_p(b_\rho)
 +\left\lfloor\frac{2q}{p^t}\right\rfloor v_p(2b_\rho+1)
=V_p(q).
\tag{18}
\]
There is no assumption that the lower block doubles without an outgoing
carry.

Given \(n=p^e q\in\mathcal H_{p,E}\) with \(n<p^d\), put
\(t=d-e\ge1\) and choose the unique \(0\le\rho<M\) satisfying
\[
\rho\equiv(a-n)(p^{d+1})^{-1}\pmod M.
\]
Define
\[
n'=n+p^d b_\rho
   =p^e(q+p^t b_\rho).
\tag{19}
\]
Then \(n'\equiv a\pmod M\). The new quotient is a \(p\)-unit with
carry count exactly \(e\), by (18), so \(n'\in\mathcal H_{p,E}\).
Furthermore
\[
n'<p^{d+B},\qquad n'\bmod p^d=n.
\tag{20}
\]
This supplies an injection into the requested progression with a fixed
digit-length penalty.

## 5. Every fixed odd progression in the binary case

Let \(p=2\), and fix \(M\ge2\) coprime to two. Thus \(M\ge3\) is
odd. Choose \(T\ge1\) with \(2^T\equiv1\pmod M\). Necessarily
\(T\ge2\), since \(M\) cannot divide \(2-1\). Put
\[
\Delta=M-1,
\qquad
b_u=\sum_{i=0}^{u-1}2^{Ti+1}
       +\sum_{i=u}^{\Delta-1}2^{Ti}
\quad(0\le u\le\Delta).
\tag{21}
\]
For each \(i\in\{0,\ldots,\Delta-1\}\), precisely one of the two
positions \(Ti,Ti+1\) is occupied. The inequality \(T\ge2\) keeps all
these occupied positions distinct. Consequently
\[
V_2(b_u)=\Delta,\qquad 0<b_u<2^{T\Delta},\qquad
b_u\equiv\Delta+u\pmod M.
\tag{22}
\]
The \(M=\Delta+1\) values of \(u\) thus represent every residue modulo
\(M\), each with exactly the same number of one-bits.

Fix \(n=2^e q\in\mathcal H_{2,E}\) with \(n<2^d\), and put
\(t=d-e\ge1\). Choose the unique \(u\in\{0,\ldots,\Delta\}\) for
which
\[
\Delta+u\equiv
 (a-2^\Delta n)(2^{d+\Delta})^{-1}\pmod M.
\]
Set
\[
n'=2^\Delta n+2^{d+\Delta}b_u
   =2^{e+\Delta}(q+2^t b_u).
\tag{23}
\]
This endpoint is congruent to \(a\pmod M\). Its displayed quotient is
odd. Because \(0<q<2^t\), the binary digits of \(q\) and \(2^t b_u\)
occupy disjoint positions; addition introduces no overlap. Hence
\[
V_2(q+2^t b_u)=V_2(q)+V_2(b_u)=e+\Delta.
\tag{24}
\]
The exact binary valuation of \(n'\) is also \(e+\Delta\ge E\).
Thus (23) preserves \(\mathcal H_{2,E}\): multiplying the old endpoint
by \(2^\Delta\) compensates exactly for the fixed extra carry count.

With \(B=(T+1)\Delta\), the height and recovery formulas are
\[
n'<2^{d+B},\qquad
\left(\frac{n'}{2^\Delta}\right)\bmod2^d=n.
\tag{25}
\]
The division here is exact by (23). To see the height bound, use
\(n<2^d\) and \(b_u+1\le2^{T\Delta}\). Formula (25) proves
injectivity even though both the valuation and the overall scale have
changed.

For a small illustration, let \(L=3\), \(E=3\), \(n=56=2^3\cdot7\),
and \(d=6\). For \(M=3\), choose \(T=2\), \(\Delta=2\), and the
target residue \(a=2\). Then \(b_1=6\) and (23) gives
\(n'=1760=2^5\cdot55\). The quotient \(55\) has five one-bits,
\(1760\equiv2\pmod3\), and \((1760/4)\bmod64=56\).
This example illustrates the construction; the universal proof is
(21)–(25).

## 6. Progression counts at arbitrary heights

For every prime \(p\), every fixed \(M\ge1\) with \(\gcd(p,M)=1\),
and every residue \(a\bmod M\), the preceding injections imply
\[
\#\{n\le X:n\in\mathcal H_{p,E},\ n\equiv a\pmod M\}
=\Theta_{p,E,M,a}(X^{\sigma_p}).
\tag{26}
\]
For \(M=1\), use the identity map and \(B=0\). For \(M>1\), use the
appropriate fixed \(B\) from (16) or (25).

For completeness, at an arbitrary sufficiently large real \(X\), choose
\[
d=\lfloor\log_p(X+1)\rfloor-B.
\]
All images of the cube \(n<p^d\) are positive integers strictly below
\(p^{d+B}\le X+1\), hence at most \(X\). Their number is at least
a fixed positive multiple of \(\lambda_p^d\), by (14). Since
\(p^{d+B}>(X+1)/p\), this gives a positive constant multiple of
\(X^{\sigma_p}\). The upper bound follows from (15).

Only one ambient-height injection is used for each lower bound; images
from different values of \(d\) are not added together. Equation (26)
asserts no equidistribution ratio or constant proportion \(1/M\).

## 7. Explicit deep residues pay all the other selected primes

For each prime \(r\ne p\), define
\[
\ell_r=\lfloor\log_r L\rfloor,\quad
k_r=\ell_r+1,\quad
\kappa_r=v_r(L!),\quad
a_r=\max(2\ell_r+1,\kappa_r).
\tag{27}
\]
Then \(r^{k_r}>L\), \(a_r\ge k_r\), and
\(a_r-k_r\ge\ell_r\). Suppose \(n\ge L\) and
\[
n\equiv-1\pmod{r^{a_r}}.
\tag{28}
\]
For every \(u=j+1\in\{1,\ldots,L\}\), since
\(u<r^{a_r}\mid n+1\), the exact denominator valuation is
\[
v_r(n-j)=v_r(u)\le\ell_r.
\tag{29}
\]
The low block of \(n-j\) is \(r^{a_r}-u\), whose decomposition
\[
r^{a_r}-u=(r^{a_r-k_r}-1)r^{k_r}+(r^{k_r}-u)
\]
exhibits \(a_r-k_r\) consecutive digits equal to \(r-1\).
They supply at least that many carries. Nonnegativity of the remaining
block-identity terms therefore yields
\[
V_r(n-j)\ge a_r-k_r\ge\ell_r\ge v_r(n-j).
\tag{30}
\]
This argument includes \(r=2\).

Summing (29) as equalities gives
\(v_r(W_L(n))=v_r(L!)=\kappa_r\). The last \(a_r\) digits of \(n\)
are all \(r-1\), so
\[
V_r(n)\ge a_r\ge\kappa_r=v_r(W_L(n)).
\tag{31}
\]
If \(r>L\), the explicit choice is simply \(a_r=1\), and every
window denominator valuation at \(r\) is zero. No relation between
the chosen finite set's largest prime and \(L\) is required.

## 8. Complete the finite-filter theorems

For fixed finite \(S\), set
\[
M_S=\prod_{r\in S\setminus\{p\}}r^{a_r}.
\tag{32}
\]
The empty product is one, and \(M_S\) is coprime to \(p\). By (26),
the endpoints
\[
n\in\mathcal H_{p,E},\qquad n\equiv-1\pmod{M_S}
\tag{33}
\]
number \(\Theta_{L,p,S}(X^{\sigma_p})\) up to height \(X\).
At \(p\), their individual local payments and whole-window failure
follow from (4)–(8). At each \(r\in S\setminus\{p\}\), all individual
payments and the whole-window payment follow from (30)–(31). Thus (33)
is contained in the set in the fixed-prime theorem.

Conversely, that full stated set is contained in the unrestricted
\(p\)-window failure set. The reviewed joint-count bound gives
\[
\#\{L\le n\le X:V_p(n)<v_p(W_L(n))\}
=O_{L,p}(X^{\sigma_p}).
\tag{34}
\]
Combining (33) and (34) proves the fixed-prime theorem, including its
binary case and the possibilities \(S=\varnothing\) or \(S=\{p\}\).

Finally, choose a prime \(p_*<L\) attaining \(\sigma_L\). The
fixed-prime theorem for \(p_*\) supplies a subset of
\(B_{L,S}^{\mathrm{ind}}(X)\) of order \(X^{\sigma_L}\); it even
pays all selected whole-window tests outside \(p_*\). The reverse
bound follows from the already reviewed unrestricted bound
\(B_L(X)=O_L(X^{\sigma_L})\). This proves (1).

## 9. Consequences and remaining scope

For every fixed width at least three, replacing full governorhood by
any fixed collection of prime-local governor tests leaves a sharp
\(X^{\sigma_L}\)-sized window-failure set. This includes testing every
prime up to any prescribed finite cutoff, however large. The binary
construction covers the smallest width \(L=3\), where two is the only
prime below the width.

The constants may be very small. The progression injection has a fixed
digit penalty \(B\) depending on the modulus; its lower bound incurs
a factor comparable to \(\lambda_p^{-B}\). Nothing here is uniform
when the selected primes, their cutoff, or the modulus grow with \(X\).
Passing to all primes would exchange these quantifiers and is not
justified by the theorem.

The construction also does not supply counterexamples inside the actual
deep R4 alignment. Its endpoints are divisible by the deliberately
failing prime \(p\), whereas that alignment requires \(p\mid n+1\)
for every \(p\le L\). Full governor runs and the all-prime endpoint
selection problem remain separate unresolved requirements.

This is a general finite-filter obstruction, not a claim of original
priority, a new Lean verdict, a catalog closure, or a solution of
Erdős396.

## Source dependencies and provenance

- JOINT_CARRY_VALUATION_BOUND.md, SHA256
  030e3e1fe91b521e6de77f264c6e7125b6d0b0823e3951893051f1ace570b95b,
  supplies the padded-word recurrences, their growth, and (34), including
  the unrestricted union bound at exponent \(\sigma_L\).
- FIXED_FINITE_PRIME_FILTER_SHARPNESS.md, SHA256
  b29c1d84a6021b37fa35a9d4a02935d8498e25de342ca5d3271cdce8e0011eb5,
  is the preceding width-nineteen finite-filter result. It remains
  unchanged; this note generalizes the width, prime, and congruence map.
- The same-repository checked BoundaryCarry source, SHA256
  19b10e83768b00b391f2f7b4a6ec038dc829bb91abc9cdf25edb7a3ae60f5a1b,
  provides the exact nonnegative block identity used in (4), (8),
  (18), and (30). Its repository source is
  research/math-fleet/workers/w10/reviews/20261130T0226/w06-boundary-carry/BoundaryCarry.lean
  at commit c5d8bcb83f815fd6bb5e8e19ae830681c58f075d.
- The root agent supplied the general-width threshold and the fixed-
  popcount binary scaling construction. This note gives the complete
  counting, congruence, selected-prime, and arbitrary-height argument.
