# The same failure exponent survives every fixed finite prime filter

The preceding small-prime local-governor sharpness result extends to any
fixed finite set of primes, including primes above nineteen. The extension
uses an explicit carry-preserving congruence construction. It does not
pass to a growing or infinite set of primes.

Put
\[
V_p(m)=v_p\binom{2m}{m},\qquad
W_{19}(n)=\prod_{j=0}^{18}(n-j),\qquad
\sigma=\log_{17}(4+\sqrt{33}).
\]
For every finite set \(S\) of primes, the number of endpoints \(19\le n\le X\)
satisfying all three conditions below is \(\Theta_S(X^\sigma)\):

1. Every shifted factor passes its own local governor test at every prime
   in \(S\cup\{17\}\):
   \[
   v_r(n-j)\le V_r(n-j)\quad(0\le j\le18,\ r\in S\cup\{17\}).
   \]
2. The full window is paid at every selected prime other than seventeen:
   \[
   v_r(W_{19}(n))\le V_r(n)\quad(r\in S\setminus\{17\}).
   \]
3. Full-window payment fails at seventeen:
   \[
   V_{17}(n)<v_{17}(W_{19}(n)).
   \]

In particular, \(S\) is allowed to contain seventeen. Its individual
shifted-factor tests hold, while its full-window test fails. This is an
ordinary theorem about fixed finite filtering, with no all-prime governor
claim or full-window witness.

## 1. The equality-payment family

Use the global family already proved in the preceding addendum:
\[
\mathcal H=\{n=17^e q:\ e\ge2,\ q\ge1,\ 17\nmid q,\ V_{17}(q)=e\}.
\]
Its proved properties are
\[
\#(\mathcal H\cap[1,X])=\Theta(X^\sigma),
\tag{1}
\]
and, for every \(n\in\mathcal H\), all nineteen individual seventeen-local
governor tests hold while
\[
V_{17}(n)=e,\qquad v_{17}(W_{19}(n))=e+1.
\tag{2}
\]
Every such endpoint is at least \(17^2>19\).

We will show that the same exponent persists in every fixed arithmetic
progression whose modulus is coprime to seventeen.

## 2. A supply of residue representatives with zero carry cost

Fix \(M\ge2\) with \(\gcd(M,17)=1\), and choose a positive integer \(T\)
such that
\[
17^T\equiv1\pmod M.
\]
Such a \(T\) exists because seventeen is a unit in the finite residue group.
For each \(0\le\rho<M\), define
\[
b_\rho=\sum_{i=0}^{\rho-1}17^{Ti},
\qquad B=T(M-1).
\]
The empty sum \(b_0\) is zero. These representatives satisfy
\[
b_\rho\equiv\rho\pmod M,\qquad 0\le b_\rho<17^B.
\tag{3}
\]
Their base-seventeen digits are all zero or one, because \(T\ge1\) makes
the occupied digit positions distinct. Therefore
\[
V_{17}(b_\rho)=0,\qquad 17\nmid2b_\rho+1.
\tag{4}
\]
For the second statement, \(b_0=0\), whereas \(b_\rho\equiv1\pmod{17}\)
when \(\rho>0\); hence \(2b_\rho+1\) is congruent to one or three.

The checked block identity now gives, for every \(t\ge1\) and
\(0\le q<17^t\),
\[
V_{17}(q+17^t b_\rho)=V_{17}(q).
\tag{5}
\]
Both the valuation of the added high block and its boundary-correction
factor vanish by (4). Equivalently, its first digit absorbs a possible
incoming carry, since \(2\cdot1+1<17\), and the remaining zero-or-one digits
generate no new carries. No assumption \(2q<17^t\) is needed.

## 3. An injective map into any fixed progression

Fix a residue class \(a\bmod M\), an ambient integer \(d\ge1\), and
\(n\in\mathcal H\) with \(n<17^d\). Write its exact factorization
\[
n=17^e q,\qquad t=d-e\ge1.
\]
Since \(17^d\) is invertible modulo \(M\), there is a unique representative
\(0\le\rho<M\) satisfying
\[
\rho\equiv(a-n)(17^d)^{-1}\pmod M.
\]
Define
\[
n'=n+17^d b_\rho
   =17^e\bigl(q+17^t b_\rho\bigr).
\tag{6}
\]
Then \(n'\equiv a\pmod M\). The quotient in parentheses remains a
seventeen-unit because \(t\ge1\); (5) preserves its exact carry count \(e\).
Thus \(n'\in\mathcal H\).

The height and injectivity are explicit:
\[
0<n'<17^{d+B},\qquad n'\bmod17^d=n.
\tag{7}
\]
The second equality recovers the original endpoint, so (6) is an injection
from \(\mathcal H\cap[1,17^d)\) into the desired progression inside
\(\mathcal H\cap[1,17^{d+B})\).

Because \(B\) is fixed once \(M\) and \(T\) are fixed, (1) and (7) give
\[
\#\{n\le X:n\in\mathcal H,\ n\equiv a\pmod M\}
=\Theta_{M,a}(X^\sigma).
\tag{8}
\]
For the lower bound at an arbitrary sufficiently large \(X\), choose
\[
d=\lfloor\log_{17}(X+1)\rfloor-B.
\]
The images in (7) are then at most \(X\), and their number is bounded below
by a fixed positive multiple of
\((4+\sqrt{33})^d\), hence of \(X^\sigma\). The upper bound follows from
the unrestricted count (1).

This argument uses one injection at each selected ambient height; it does
not add the images from different heights or assume they are disjoint.
For \(M=1\), take the identity map and \(B=0\), so (8) follows directly
from (1). No equidistribution statement or proportion \(1/M\) is asserted.

## 4. Explicit deep residues force every selected local test

For a prime \(r\ne17\), define the integer parameters
\[
\ell_r=\lfloor\log_r19\rfloor,\qquad
k_r=\ell_r+1,\qquad
\kappa_r=v_r(19!),
\]
\[
a_r=\max(k_r+\ell_r,\kappa_r).
\tag{9}
\]
Thus \(r^{k_r}>19\), \(a_r\ge k_r\), and \(a_r-k_r\ge\ell_r\).
Suppose
\[
n\equiv-1\pmod{r^{a_r}}.
\tag{10}
\]
For \(u=j+1\in\{1,\ldots,19\}\), the exact term valuation is
\[
v_r(n-j)=v_r(u)\le\ell_r,
\tag{11}
\]
because \(r^{a_r}>19\ge u\) and \(r^{a_r}\mid n+1\).

The low block of \(n-j\) is \(r^{a_r}-u\), and it decomposes as
\[
r^{a_r}-u
=(r^{a_r-k_r}-1)r^{k_r}+(r^{k_r}-u).
\tag{12}
\]
Its highest \(a_r-k_r\) digits in that low block are all \(r-1\).
Doubling each of those digits generates a carry, regardless of the
incoming carry. The checked block identity has only nonnegative additional
terms, so
\[
V_r(n-j)\ge V_r(r^{a_r}-u)
\ge a_r-k_r\ge\ell_r\ge v_r(n-j).
\tag{13}
\]
This proves every shifted individual \(r\)-local governor test.
It includes \(r>19\): then \(\ell_r=0\), \(k_r=a_r=1\), and all the
shifted denominator valuations are zero.

The same residue also pays the entire window at \(r\). Summing (11) as
equalities gives
\[
v_r(W_{19}(n))=\sum_{u=1}^{19}v_r(u)=\kappa_r.
\]
The last \(a_r\) base-\(r\) digits of \(n\) are all \(r-1\), hence
\[
V_r(n)\ge a_r\ge\kappa_r=v_r(W_{19}(n)).
\tag{14}
\]
All parameters in (9) are fixed integers independent of the endpoint.

For orientation, the powers in (9) are \(2^{16}\), \(3^8\), \(5^3\),
\(7^3\), \(11^3\), \(13^3\), and \(19^3\) for those respective primes;
for every prime greater than nineteen, one factor of that prime suffices.
Seventeen is excluded from this forcing modulus because the family must
retain its intended full-window failure there.

## 5. Assemble the finite-prime theorem

For the given finite prime set \(S\), put
\[
M_S=\prod_{r\in S\setminus\{17\}}r^{a_r}.
\]
This modulus is coprime to seventeen. By (8), the endpoints
\[
n\in\mathcal H,\qquad n\equiv-1\pmod{M_S}
\tag{15}
\]
have cardinality \(\Theta_S(X^\sigma)\) through height \(X\).
For every \(r\in S\setminus\{17\}\), equations (13)–(14) supply all
individual tests and full-window payment. At seventeen, the family already
supplies all individual tests and the failure in (2). Thus (15) is contained
in the set stated at the start of this addendum.

That full stated set is, in turn, contained in the unrestricted
seventeen-window failure set. The reviewed joint-count theorem bounds
the latter by \(O(X^\sigma)\). Combining this upper bound with (15)
proves the claimed \(\Theta_S(X^\sigma)\) order.

One may therefore select every prime up to any fixed cutoff, however large,
and impose all the corresponding individual governor tests. The same
exponent of seventeen-window failure survives. Selected primes other than
seventeen can even be required to pay the entire window.

## 6. Fixed parameters and remaining limitations

The modulus, the prime set, and the digit-length penalty \(B\) are fixed
before the height tends to infinity. The lower-bound constants can be very
small: the injection incurs a factor comparable to
\((4+\sqrt{33})^{-B}\), and \(B\) depends on the chosen finite modulus.
No uniform lower bound is asserted for a growing cutoff or a prime set
depending on \(X\). Passing from all fixed finite tests to the simultaneous
condition at every prime would interchange these quantifiers and is not
justified.

The family does not establish full governor runs. Primes outside the
selected finite set remain uncontrolled. It also remains incompatible
with the actual deep R4 alignment at seventeen: every member is divisible
by \(17^2\), whereas that alignment requires \(17\mid n+1\).

The carry-preserving congruence injection is a further ordinary theorem
about the finite-filter method. The earlier reviewed notes and formal
helpers remain unchanged. It asserts no Lean verdict, original priority,
catalog closure, or solution of the all-prime endpoint problem.

## Source dependencies

- SMALL_PRIME_LOCAL_GOVERNOR_SHARPNESS.md, SHA256
  b7185c3032a59accf871abf0d6932904da092b816fd425e13260d1bce0ef3892,
  supplies the global family, its seventeen-local properties, and its
  arbitrary-height count.
- JOINT_CARRY_VALUATION_BOUND.md, SHA256
  030e3e1fe91b521e6de77f264c6e7125b6d0b0823e3951893051f1ace570b95b,
  supplies the unrestricted fixed-prime upper bound.
- The same-repository checked BoundaryCarry source, SHA256
  19b10e83768b00b391f2f7b4a6ec038dc829bb91abc9cdf25edb7a3ae60f5a1b,
  supplies the exact block identity used in (5) and (13).
