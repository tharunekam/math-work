# The sharp error exponent survives every small-prime local governor test

This is an ordinary mathematical addendum to the reviewed joint carry and
valuation bound. It identifies a precise limitation of the governor-run
transfer. The prime conditions in the statement are all primes below nineteen;
governor payment at primes at least nineteen is not established.

Write
\[
V_r(m)=v_r\binom{2m}{m},\qquad
W_{19}(n)=\prod_{j=0}^{18}(n-j),
\]
and define the small-prime local governor filter
\[
\mathcal A=
\{n\ge19:\ 
  v_r(n-j)\le V_r(n-j)
  \text{ for every }0\le j\le18
  \text{ and every prime }r<19\}.
\]
Thus every shifted factor passes each of its own small-prime governor tests.
This definition does not say that those factors are governors at all primes.

Let
\[
\lambda=4+\sqrt{33},\qquad
\sigma=\log_{17}\lambda=0.8035785434\ldots.
\]
Then
\[
\boxed{\ 
\#\{19\le n\le X:\ n\in\mathcal A,\
  V_{17}(n)<v_{17}(W_{19}(n))\}
=\Theta(X^\sigma).\ }
\tag{1}
\]
In particular, even after imposing every small-prime local governor test,
the set failing some small-prime whole-window payment still has order
\(\Theta(X^\sigma)\). The exponent in the reviewed bound cannot be reduced
by this filtering alone.

## 1. A family with exact payment at the first term and a missing window unit

Consider the global set
\[
\mathcal H=\{n=17^e q:\ e\ge2,\ q\ge1,\ 17\nmid q,\ V_{17}(q)=e\}.
\tag{2}
\]
The exact exponent and quotient are unique for each endpoint in this set.
Multiplication by a power of seventeen adds no carries, so
\[
V_{17}(n)=V_{17}(q)=e=v_{17}(n).
\tag{3}
\]
Since \(17^e>18\), the only offsets in \(0,\ldots,18\) whose terms are
divisible by seventeen are zero and seventeen. Their valuations are
respectively \(e\) and one. Hence
\[
v_{17}(W_{19}(n))=e+1>V_{17}(n).
\tag{4}
\]

Every shifted factor nevertheless passes its own seventeen-local governor
test. At offset zero this is (3). At offsets other than zero and seventeen,
the denominator valuation is zero. At the remaining offset,
\[
n-17=17\bigl(17^{e-1}q-1\bigr).
\]
The quotient in parentheses is a seventeen-unit, so the denominator valuation
is exactly one. Its lowest \(e-1\) base-seventeen digits are all sixteen.
Doubling it produces a carry at each of those positions, and therefore
\[
V_{17}(n-17)
=V_{17}(17^{e-1}q-1)\ge e-1\ge1.
\tag{5}
\]
The extra valuation required by the full window comes from the second term
\(n-17\), even though both affected terms are paid individually.

Already this gives an explicit infinite seventeen-local counterfamily:
take \(q=17^e-1\). Its \(e\) base-seventeen digits are all sixteen, so
\(V_{17}(q)=e\), and (2) applies for every \(e\ge2\).

## 2. The family has order \(X^\sigma\)

Use the padded-word convention from the reviewed joint-count theorem.
Let \(a_{17}(d)\) count seventeen-unit words whose digit length plus carry
count is exactly \(d\). Its generating function and recurrence are
\[
\sum_{d\ge0}a_{17}(d)x^d
=\frac{8x(1+2x)}{1-8x-17x^2},
\]
\[
a_{17}(1)=8,\quad a_{17}(2)=80,\quad
a_{17}(d)=8a_{17}(d-1)+17a_{17}(d-2)\quad(d\ge3).
\]
The positive recurrence gives \(a_{17}(d)=\Theta(\lambda^d)\).

For an ambient cube \(n<17^d\), a word of length \(t\) with carry count
\(k\) and cost \(t+k=d\) gives
\[
e=k=d-t,\qquad n=17^e q.
\]
The word's unit condition makes this the exact valuation of the endpoint.
It belongs to (2) precisely when \(k\ge2\). Conversely every endpoint in
\(\mathcal H\) below \(17^d\) gives this unique padded word. The global
definition of \(\mathcal H\) does not depend on the ambient digit length.

Let \(U_t(k)\) count unit words of length \(t\) with exactly \(k\) carries,
and let \(U_0(k)=0\). The exact cube identity is
\[
\#(\mathcal H\cap[1,17^d))
=a_{17}(d)-U_d(0)-U_{d-1}(1).
\tag{6}
\]
For \(d\ge2\), the two excluded terms have the bounds
\[
U_d(0)\le8\cdot9^{d-1},\qquad
U_{d-1}(1)\le8(d-1)9^{d-2}.
\]
Indeed, the initial unit digit has eight choices for either outgoing carry;
each later transition has at most nine choices, and there are at most
\(d-1\) positions for the single carry.

Since \(\lambda=4+\sqrt{33}>9\), the excluded terms are
\(O(d\,9^d)=o(\lambda^d)\). Thus (6) has order \(\Theta(\lambda^d)\).
Monotonicity of the fixed set \(\mathcal H\) between consecutive powers of
seventeen extends the result to every real height:
\[
\#(\mathcal H\cap[1,X])=\Theta(X^\sigma).
\tag{7}
\]
This interpolation does not treat different padded lengths as different
endpoints at the same height; the fixed-height correspondence in (6) is
one-to-one.

## 3. Remove the failures at every other small prime

For a fixed prime \(r<17\) and offset \(0\le j\le18\), consider the endpoints
whose shifted factor fails its own \(r\)-local governor test:
\[
v_r(n-j)>V_r(n-j).
\]
The substitution \(m=n-j\) is injective and has \(1\le m\le X\).
The exact single-shift theorem from the joint-count note therefore bounds
their number by
\[
O_r(X^{\sigma_r}),\qquad \sigma_r=\log_r\lambda_r.
\]
The independently certified exponent comparisons give
\[
\sigma_r<\frac{803}{1000}
\quad(r=2,3,5,7,11,13),\qquad
\sigma>\frac{803}{1000}.
\tag{8}
\]
A finite union over these six primes and nineteen shifts consequently
removes at most
\[
O(X^{803/1000})=o(X^\sigma)
\tag{9}
\]
endpoints from \(\mathcal H\). No independence or equidistribution
assumption is used: (9) is a global upper bound, so it also bounds the
number removed from any subset.

Every surviving endpoint lies in \(\mathcal A\), by (3), (5), and the
removal of all the other small-prime failures. Every survivor still fails
whole-window payment at seventeen, by (4). Equations (7)–(9) give the
lower bound in (1).

For the upper bound, the survivors are a subset of the unrestricted
seventeen-window failure set. The reviewed bound gives that set cardinality
\(O(X^{\sigma_{17}})=O(X^\sigma)\). This completes (1). The same reasoning
and the unrestricted union upper bound prove the stated order for
small-prime window failure after all small-prime local governor tests.

## 4. A concrete illustration

The endpoint
\[
n=43061=17^2\cdot149
\]
belongs to this filtered failure set. The quotient \(149\) has base-seventeen
digits \(8,13\), written from high to low. Doubling gives two carries,
so the seventeen payment at the endpoint is two, whereas the full-window
valuation is three.

Exact Legendre calculations verify
\[
v_r(n-j)\le V_r(n-j)
\quad(0\le j\le18,\ r\in\{2,3,5,7,11,13,17\}).
\]
All 133 valuation pairs are recorded in
SMALL_PRIME_LOCAL_GOVERNOR_SHARPNESS_EXAMPLE.json, SHA256
9f760a747fbe7726d62ba89804abb6a19e7bfb7e25a512b4ac007ee6438c65dd.
The illustrative example was found among the 72 two-digit quotient words
having two carries; twelve of those endpoints pass all the small-prime
local tests. These small calculations illustrate (1); they are not its proof.

The example is not a full governor run. For instance,
\[
n-1=43060=20\cdot2153,
\]
where \(2153\) is prime, and
\[
v_{2153}(43060)=1,\qquad V_{2153}(43060)=0.
\]
The latter equality follows directly from the first-power Legendre terms:
the quotient is twenty and \(2\cdot43060<2153^2\), so the valuation
difference is \(40-2\cdot20=0\).

## 5. Seventeen captures the unrestricted error to lower order

Let \(F_{r,19}(X)\) be the exact fixed-prime whole-window failure count,
let \(B_{19}(X)\) count the union over primes below nineteen, and let
\(U_{19}(X)\) be the sum-of-exact-local-counts bound from the finite-count
addendum. Put
\[
\tau=\max_{r<17,\ r\ {\rm prime}}\sigma_r<803/1000.
\]
Set inclusion and the proved fixed-prime bounds give
\[
0\le B_{19}(X)-F_{17,19}(X)
\le\sum_{r<17}F_{r,19}(X)=O(X^\tau).
\tag{10}
\]
Since \(F_{17,19}(X)=\Theta(X^\sigma)\) with \(\sigma>\tau\),
\[
B_{19}(X)\sim F_{17,19}(X).
\tag{11}
\]
The cap by \(X-18\) in \(U_{19}\) eventually becomes inactive, because
the sum of the local counts is \(O(X^\sigma)=o(X)\). The same comparison
then also gives
\[
U_{19}(X)\sim F_{17,19}(X)\sim B_{19}(X).
\tag{12}
\]
Thus the finite union bound is asymptotically exact for the unrestricted
small-prime failure count, although it remains a conservative union bound
at each finite height. Statements (10)–(12) are not assertions about errors
conditioned on full governor runs.

## 6. What the obstruction leaves open

The family proves that requiring every shifted factor to pass every governor
test at a prime below nineteen does not lower the exponent of the
small-prime window error. A sharper estimate using the full governor-run
hypothesis would have to use information beyond these local small-prime
conditions.

The conditions at primes at least nineteen are not established for the
family. They may remove additional endpoints, and no lower bound is asserted
for the intersection with full governor runs. The family is also incompatible
with the actual deep R4 alignment at seventeen: it has \(n\equiv0\pmod{17}\),
whereas that alignment forces \(n\equiv-1\pmod{17}\). This is a limitation
of small-prime local-governor filtering in the unaligned transfer argument,
not an obstruction to the aligned endpoint search.

The proofs use the frozen JOINT_CARRY_VALUATION_BOUND.md
(SHA256 030e3e1fe91b521e6de77f264c6e7125b6d0b0823e3951893051f1ace570b95b),
the exact exponent certificates
(SHA256 6a44ff7858084c6782ccbbb4d9cc1b908d2a1019098240ca90c2493cf6a0f8ac),
and the reviewed exact finite-count addendum. This is an ordinary proof of
a method limitation, with no Lean verdict, originality claim, catalog-parent
closure, or unconditional full-window solution.
