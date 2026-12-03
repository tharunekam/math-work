# A positive, disjoint cross-support payment for selected cubic losses

## Result and scope

This note proves an actual coefficientwise positive allocation from the
complete variance term. It pays a specified family of negative centered
cubic monomials using different supports at the same output degree.

Let s>1 be odd and squarefree with mu(s)=-1. Its leading pure-component
cubic loss is
\[
B_s x^{3s},\qquad B_s=\frac{s\varphi(s)\rho(s)^3}{24}>0.
\]
Suppose 3s-1=K e with e>1 odd squarefree. A finite, explicit arithmetic
criterion below makes a positive e-variance block at degree 3s larger than
B_s. The certified families are:

* K=2 and e has at most two prime factors;
* K=4 and e has at most two prime factors, with one explicit additional
  donor at s=47;
* K=8 and e is prime.

Here e is odd, so K is the exact power of two dividing 3s-1 in these
three families. No statement about their density or infinitude is used.
The theorem applies to every qualifying s, including composite sources;
it is not restricted to prime s.

Writing Q for the entire positive variance contribution and F for the
union of these source families, the result is
\[
\boxed{Q(x)-\sum_{s\in F}B_sx^{3s}\succeq0.}
\tag{1}
\]
Each selected coefficient has a strict positive surplus. The allocations
are disjoint, even when a support is used at more than one output degree.
No complete first-row or catalogue coefficient sign is claimed. The
unpaid centered terms retain all their correlations and their unresolved
signs.

## 1. Reviewed normalization and the precise loss being paid

Use the finite-cutoff centered expansion from the frozen input report:
\[
L_D=\ell+\sum_{e>1}W_eF_e,\qquad
\rho(k)=\prod_{\substack{p\mid k\\p\ {\rm odd}}}(p+1)^{-1},
\]
\[
F_e(x)=\sum_{e\mid k}\frac{\rho(k)}k x^k,
\qquad \ell=F_1,
\qquad \mathbb E W_e^2=e^3.
\tag{2}
\]
Every e in a centered component is odd squarefree. All series can first
be truncated at any N at least as large as the coefficient in question.
Every prime through N has its prescribed probability 1/(p+1); all
prime-power multiples remain in (2).

Put h(x)=sinh(ell(x)/2). Then h has nonnegative coefficients, h_1=1/2,
and the full variance part is
\[
\boxed{Q(x)=\frac14h(x)\sum_{e>1}e^3F_e(x)^2\succeq0.}
\tag{3}
\]
The existing decomposition is a=A_0+Q+T, where A_0=2h and a_n=A_(1,n)
is the odd-prime completed first row. The full first row is
Gamma_(1,n)=(2+(-1)^(n+1))a_n/3. At every funded degree n=3s the
multiplier is one, since s is odd. There is no further first-row divisor
dilation, because gcd(1,n)=1.

The pure s contribution to the third centered moment is
\[
\mathbb E W_s^3 F_s^3
=\mu(s)s^4\varphi(s)F_s^3.
\]
In the hyperbolic-sine expansion it is multiplied by cosh(ell/2)/24.
Consequently its degree-3s monomial is exactly -B_sx^(3s) for mu(s)=-1.
It is an individually identified term in T, not an assumed sign for
the complete cubic coefficient. Also
\[
\boxed{0<B_s<\frac1{24s}.}
\tag{4}
\]
Indeed,
\[
24sB_s=
\prod_{p\mid s}\left(\frac p{p+1}\right)^2
\prod_{p\mid s}\frac{p-1}{p+1}<1.
\]
All factors are positive and strictly below one.

## 2. Exact generic donor criterion

For odd squarefree e define
\[
\rho_{\mathrm{off},e}(u)
=\prod_{\substack{p\mid u\\p\ {\rm odd},\ p\nmid e}}(p+1)^{-1},
\qquad
f(e)=e^2\rho(e)^2=\prod_{p\mid e}\left(\frac p{p+1}\right)^2.
\]
The exact identity rho(eu)=rho(e)rho_off_e(u) includes arbitrary prime
powers and shared prime factors. For an integer K>=2 put
\[
S_K(e)=\sum_{u=1}^{K-1}
\frac{\rho_{\mathrm{off},e}(u)\rho_{\mathrm{off},e}(K-u)}{u(K-u)}.
\tag{5}
\]
If 3s-1=K e, the residual-one contribution from support e in (3) is
\[
\boxed{D_{s,e}=
\frac18[x^{Ke}]e^3F_e^2
=\frac{e\rho(e)^2}{8}S_K(e)
=\frac{f(e)}{8e}S_K(e).}
\tag{6}
\]
The factor 1/8 is h_1/4. The sum (5) counts both orders of a pair when
the two parts differ and counts a diagonal pair once.

Thus the explicit sufficient condition
\[
\boxed{K S_K(e) f(e)\ge1}
\tag{7}
\]
implies
\[
D_{s,e}\ge\frac1{8Ke}
=\frac1{8(3s-1)}>\frac1{24s}>B_s.
\tag{8}
\]
This criterion is valid for any integer K>=2, not just powers of two.
It is a finite arithmetic test for a selected donor, with no
prime-distribution or short-interval premise. If desired, the exact
weaker threshold is D_(s,e)>=B_s; (7) is the convenient uniform bound
used here.

The donor is different from the source: e=s would imply (3-K)s=1,
impossible for s>1. We are using only the positive variance block of
support e, not claiming that its entire resummed component is positive.

## 3. Certified factor-2 and factor-4 families

In both cases 3 does not divide e, since 3 does not divide 3s-1.
As e is odd, every prime dividing e is at least five.

### K=2

There is only the pair (1,1), so S_2(e)=1. If e has one or two distinct
prime factors,
\[
f(e)\ge\left(\frac56\frac78\right)^2
=\frac{1225}{2304}>\frac12.
\tag{9}
\]
The same bound is valid in the one-prime case because its minimum,
(5/6)^2, is larger. Thus (7) holds strictly for every source in this
family.

### K=4

Because 3 does not divide e, the three ordered pairs give
\[
S_4(e)=\frac1{12}+\frac14+\frac1{12}=\frac5{12}.
\tag{10}
\]
Condition (7) is f(e)>=3/5.

For one prime, f(e)>=(5/6)^2>3/5. For two prime factors neither of
which is five, distinctness gives
\[
f(e)\ge(77/96)^2>3/5.
\]
If e=5q with q prime and q>=17, then
\[
f(e)\ge(85/108)^2>3/5.
\]
The only remaining possible second primes are 7, 11, and 13:

* e=35 gives s=47 and will receive one extra donor below;
* e=55 makes (4e+1)/3 nonintegral;
* e=65 gives s=87=3*29, whose Moebius value is +1, so it is not a
  negative-cubic source of this theorem.

This exhausts the two-prime cases without a coefficient scan.

### The exact additional donor at s=47

The e=35 block from (6) is
\[
D_{47,35}=\frac{175}{221184}.
\]
At the same output degree 141, use also support e=7 and the two
ordered coefficient pairs (28,112) and (112,28) in F_7^2. Their sum
has total degree 140, and rho(28)=rho(112)=1/8. Thus this extra
positive variance contribution is
\[
\frac18\,7^3\frac{2}{(8\cdot28)(8\cdot112)}
=\frac7{16384}.
\]
The exact source loss is B_47=1081/1327104. Therefore
\[
\boxed{D_{47,35}+\frac7{16384}-B_{47}
=\frac{67}{165888}>0.}
\tag{11}
\]
The two donations have different supports, so they do not count the
same variance term twice. They need no hypothesis about a complete
degree-141 coefficient.

## 4. Certified factor-8 family

Suppose K=8 and e is an odd prime. Integrality of s=(8e+1)/3 requires
e=1 modulo 3. Thus e cannot be 3, 5, or 11. The cases are e=7 or
e>=13. The deterministic index e=1 is excluded: it is not a centered
variance support.

For a prime e>=13, no odd prime dividing any u<=7 divides e. Hence
\[
S_8(e)=\frac1{28}+\frac1{24}+\frac1{180}+\frac1{16}
=\frac{733}{5040}.
\tag{12}
\]
The four summands group respectively (1,7), (2,6), (3,5), and (4,4),
including both orders in the first three. Since
\[
8S_8(e)f(e)\ge
\frac{733}{630}\left(\frac{13}{14}\right)^2
=\frac{123877}{123480}>1,
\]
criterion (7) holds.

For e=7, the two endpoint pairs alone give S_8(7)>=2/7, since
rho_off_7(7)=1. Thus
\[
8S_8(7)f(7)\ge\frac{16}{7}\frac{49}{64}=\frac74>1.
\]
This covers s=19. It uses a different degree from the additional
e=7 donor at s=47.

## 5. Global disjointness and the exact gain

Define F to contain precisely the odd squarefree s>1 with mu(s)=-1
which satisfy one of the three certified factorizations above. For
each s choose the donor in (6), except that s=47 uses the two
specified positive contributions. The donor is strictly larger than
B_s in every case.

Every chosen term belongs to the positive expansion (3) at output
degree 3s. Two different sources have different output degrees, so
their selections cannot overlap. Within s=47 the supports are
different. These statements prove disjointness as labelled variance
terms; no independence of W_s and W_e is required.

More explicitly, allocate the fraction B_s/D_s of each selected
positive term to source s. This fraction lies in (0,1), it pays
exactly B_s, and it leaves all other variance terms unchanged.
The construction proves (1). Infinite formal sums cause no issue:
each fixed coefficient involves finitely many supports, and at most
one selected source has output degree equal to that coefficient.

In particular P=A_0+Q also obeys P-sum_(s in F)B_sx^(3s)>=0
coefficientwise. The full first row can be regrouped as
\[
a=\left(P-\sum_{s\in F}B_sx^{3s}\right)
 +\left(T+\sum_{s\in F}B_sx^{3s}\right).
\tag{13}
\]
The first bracket is proved nonnegative. The second is the original
centered expansion with these specifically identified negative
cubic monomials removed. Its sign is not proved. Higher monomials
from the same cubic components, unselected cubic losses, and all
mixed higher terms still require control.

This is a constructive positive step beyond the failure of own-support
payment. It does not assert that the arithmetic criterion covers all
negative supports, that the certified sets are infinite, or that
the remaining global allocation follows from (13). The source s=3,
for example, would have e=1 and K=8, and is explicitly outside the
variance-support criterion.

## 6. Exact checks and provenance

The compact checker evaluates only S_2, S_4, the displayed S_8
constants, the factor-count inequalities, and the single necessary
s=47 exception. It retains the stated ordered-pair multiplicities.
It computes no complete first-row coefficient or coefficient range.

The original centered expansion and pure-component loss formula are
reused from the frozen sibling inputs. The parent agent and this
author both developed the factor-2/factor-4 donation argument during
the working exchange; the parent proposed including the factor-8
case. This contribution is disclosed: the parent discussion is not
independent review of this packet. The general negative-Moebius
source bound, exceptional donor accounting, and formal allocation
are proved explicitly above. Independent noncontributor review is
separate. There is no remote write, native verification, novelty
claim, or whole-catalogue sign claim.
