# Exact component resummation and a necessary change in allocation

## Results and limits

This note continues the reviewed centered first-row decomposition. It makes
three precise statements about attempts to pay its negative terms:

1. Resumming every power of one centered component does not make that component
   nonnegative. For every odd squarefree e>1 with mu(e)=-1, the complete group
   using that same component has a negative coefficient at degree 3e.
2. The negative cubic term cannot uniformly be paid by a fixed multiple of its
   own variance contribution. Even adding a disjoint allocation of the entire
   deterministic mean-log baseline cannot fix that scheme for all primes.
3. After all groups with one repeated component have been resummed, the complete
   remaining mixed-component series still has a negative coefficient:
   \[
   [x^{19}]\mathcal K=-5/294912.
   \]
   Its first nonzero coefficient, at degree 17, is positive.

These are obstructions to specific allocation and resummation rules. They are
not negative coefficients of the complete first row a, nor of the full
catalogue average. Cross-component variance, positive higher terms, and other
global groupings remain available. In particular the complete positive
variance series has infinite total coefficient mass, so the finite-baseline
obstruction below does not dispose of that resource.

All claims use the actual growing cutoff and retain mixed-prime components.
There is no coefficient-range search, remote access, native verification,
or novelty claim.

## 1. The exact grouping

Retain the centered-budget report's notation at a finite degree bound N:
\[
L_D=\ell+Z_D,\qquad
Z_D=\sum_{e>1}W_eF_e,\qquad
\ell=\sum_{k=1}^N\frac{\rho(k)}k x^k,
\]
\[
\rho(k)=\prod_{\substack{p\mid k\\p\ {\rm odd}}}\frac1{p+1},
\qquad
F_e=\sum_{\substack{1\le k\le N\\e\mid k}}\frac{\rho(k)}k x^k.
\tag{1}
\]
The e are squarefree odd integers formed from primes at most N.
For each such prime, independently,
\[
W_p=p-p(p+1)I_p,\qquad \Pr(I_p=1)=1/(p+1),\qquad
W_e=\prod_{p\mid e}W_p.
\]
The variables W_e are generally dependent when their supports overlap.
No independence of different W_e will be assumed.

Put
\[
A_0=2\sinh(\ell/2),\qquad h_n=[x^n]\sinh(\ell/2),
\]
and define the entire group with one repeated component by
\[
\boxed{\mathcal J_e=
\mathbb E\left[2\sinh\{(\ell+W_eF_e)/2\}\right]-A_0.}
\tag{2}
\]
This is an algebraic selection of terms from the centered-moment expansion.
It is not a conditional expectation obtained by independently switching off
all other W_f. Such components are not mutually independent.

Since E W_e=0, (2) collects exactly those terms of centered order r>=2
for which every one of the r support indices equals e. Partitioning all
ordered support tuples into these groups and the remaining tuples gives
\[
\boxed{a=A_0+\sum_{e>1}\mathcal J_e+\mathcal K.}
\tag{3}
\]
Here \(\mathcal K\) includes every tuple with at least two different support
indices and its full expectation. This retains, rather than discards, all
mixed-prime correlations.

The sum in (3) is finite at every coefficient. Each F_e starts at degree e,
and the first possible term of J_e is its variance term at degree 2e+1.
All statements below stabilize on increasing N. Here a_n is the odd-prime
completed first-row entry A_(1,n). The full first-row kernel has no
additional divisor dilation, since gcd(1,n)=1, and its exact prime-two
completion is Gamma_(1,n)=(2+(-1)^(n+1)) a_n/3. At the witness degrees
3e, 17, and 19, which are odd, this multiplier is one.

## 2. Exact first cubic coefficient of a resummed component

For odd squarefree e,
\[
\mathbb E W_e^2=e^3,\qquad
\mathbb E W_e^3=\mu(e)e^4\varphi(e),\qquad
[x^e]F_e=\rho(e)/e.
\tag{4}
\]
At degree 3e, centered orders at least four cannot contribute. The variance
term uses [x^(2e)]F_e^2 and h_e. The possible degree 3e term of F_e^2 is
multiplied by the zero constant coefficient of sinh(ell/2).
Therefore
\[
\boxed{
[x^{3e}]\mathcal J_e=
\frac{e\rho(e)^2}{24}
\left\{6h_e+\mu(e)\varphi(e)\rho(e)\right\}.}
\tag{5}
\]
Thus the whole resummation at this first cubic degree is completely known
from the deterministic coefficient h_e.

### A universal negative family

For every odd squarefree e>1 with mu(e)=-1,
\[
\boxed{[x^{3e}]\mathcal J_e<0.}
\tag{6}
\]

To prove this, use rho(k)<=1 and the positive Taylor coefficients of sinh:
\[
\ell\preceq-\log(1-x),\qquad
h_n\le \frac12 c_n,\qquad
c_n=\binom{2n-2}{n-1}/4^{n-1}.
\tag{7}
\]
The symbol \(\preceq\) means coefficientwise comparison. The identity
2 sinh(-log(1-x)/2)=x(1-x)^(-1/2) gives the stated c_n.

The sequence c_n decreases. It also obeys
\[
c_n\le(2n-1)^{-1/2}.
\tag{8}
\]
For an elementary proof, start with c_1=1 and use
c_(n+1)/c_n=(2n-1)/(2n); the induction reduces to
(2n-1)(2n+1)<4n^2.

If e=p is prime and p>=7, then
\[
6h_p\le3c_p\le3c_7=693/1024<3/4
\le(p-1)/(p+1)=\varphi(p)\rho(p).
\]
The remaining two primes follow from the exact mean-log coefficients:
\[
h_3=1/16,\qquad h_5=29/768.
\tag{9}
\]
They give respectively
\[
[x^9]\mathcal J_3=-1/1024,\qquad
[x^{15}]\mathcal J_5=-845/331776.
\tag{10}
\]

If mu(e)=-1 and e is composite, e has at least three distinct odd primes.
The function sqrt(p)(p-1)/(p+1) increases with p and is greater than one
for p>=5. Thus, using the three smallest possible primes,
\[
\sqrt e\,\varphi(e)\rho(e)
=\prod_{p\mid e}\frac{\sqrt p(p-1)}{p+1}
\ge\frac{\sqrt{105}}4.
\tag{11}
\]
Additional prime factors do not decrease this bound. On the other hand,
for e>=2, (8) gives
\[
3c_e\sqrt e\le3\sqrt{\frac e{2e-1}}\le\sqrt6
<\frac{\sqrt{105}}4.
\]
Combining this with (7) proves 6h_e<phi(e)rho(e), hence (6).
This proof includes mixed-prime supports such as e=105; it does not replace
the centered expansion by independent single-prime terms.

## 3. No uniform payment from the corresponding variance term

For an odd prime p, denote the magnitude of its first negative cubic term
and its own positive variance contribution at degree 3p by
\[
B_p=\frac{p(p-1)}{24(p+1)^3},\qquad
V_p=\frac{p}{4(p+1)^2}h_p.
\tag{12}
\]
Thus [x^(3p)]J_p=V_p-B_p. These are two different contributions at the
same degree, with all cutoff primes included in h_p.

Since h_p>0, their ratio is
\[
\boxed{\frac{B_p}{V_p}=\frac{p-1}{6(p+1)h_p}
\ge\frac{\sqrt p}{6}.}
\tag{13}
\]
Indeed, h_p<=c_p/2<=1/(2 sqrt(p)) and
(p-1)/(p+1)>=1/2. Hence no finite universal constant C makes
B_p<=C V_p for every odd prime p.

This is stronger than a negative coefficient at one small degree:
even a fixed overcount of each corresponding variance contribution cannot
pay the whole family. It does not restrict the positive variance terms
belonging to other supports at the same degree.

The precise asymptotics need no information on prime distribution:
\[
pB_p\longrightarrow1/24,\qquad
pV_p=\frac{p^2}{4(p+1)^2}h_p\longrightarrow0,
\]
since (7)--(8) force h_p to zero. Therefore, for every fixed C>=0,
\[
\boxed{p(B_p-CV_p)\longrightarrow1/24}
\quad\hbox{along odd primes.}
\tag{14}
\]

## 4. The deterministic baseline cannot supply all those deficits

In this section ell and F_e denote the stabilized deterministic series, with
all positive k included. Equivalently one takes increasing finite degree
bounds in their nonnegative coefficient sums. This does not introduce an
infinite random squarefree integer or interchange a signed expected series.

The deterministic mean-log series has finite total coefficient mass.
An Euler product with nonnegative terms gives
\[
\ell(1)=\sum_{n\ge1}\frac{\rho(n)}n
=2\prod_{p\ {\rm odd}}\left(1+\frac1{p^2-1}\right)
=\frac32\sum_{n\ge1}\frac1{n^2}<3.
\tag{15}
\]
For example, the final convergence and strict bound follow from
1/n^2<1/(n(n-1)) for n>=2. Consequently
\[
\boxed{\sum_{n\ge1}(A_0)_n=2\sinh\{\ell(1)/2\}<\infty.}
\tag{16}
\]
Only nonnegative series are interchanged in this calculation.

In contrast, by (14),
\[
\sum_{p\ {\rm odd}}\max(0,B_p-CV_p)=\infty
\tag{17}
\]
for every fixed C>=0, because the sum of reciprocal primes diverges.
One elementary justification of that last fact is that convergence would
bound all finite Euler products product_(p<=X)(1-1/p)^(-1): their logarithms
are bounded by 2 sum_(p<=X)1/p. Each such product is at least the harmonic
sum through X, a contradiction.

This yields a precise allocation obstruction. There cannot exist
nonnegative allocations u_(p,n) satisfying both
\[
\sum_p u_{p,n}\le(A_0)_n\quad\hbox{for every n},
\qquad
B_p\le C V_p+\sum_n u_{p,n}\quad\hbox{for every odd prime p}.
\tag{18}
\]
Summing the nonnegative unpaid deficits would contradict (16)--(17).
This even allows the baseline mass to move across degrees, a relaxation of
the degree-preserving allocation actually needed for coefficients.

The conclusion concerns the baseline plus a fixed multiple of the
corresponding variance term at each degree 3p. It does not allow or rule out
payment from other supports' variance terms at that degree.

Indeed, the full variance resource is different. For every odd squarefree e,
the same Euler product gives
\[
F_e(1)=\ell(1)/e^2.
\tag{19}
\]
For p|e, restricting its exponent to be positive replaces the local factor
p^2/(p^2-1) by 1/(p^2-1), a ratio 1/p^2. Thus
\[
\sum_{e>1}e^3F_e(1)^2
=\ell(1)^2\sum_{\substack{e>1\\e\ {\rm odd\ squarefree}}}\frac1e
=\infty.
\tag{20}
\]
This is a monotone identity for a nonnegative variance series. It explains
why the finite-baseline obstruction does not refute the full positive
variance budget: cross-support allocation remains a real, unevaluated option.

## 5. The complete mixed remainder also changes sign

The remaining K in (3) cannot simply be declared nonnegative. We prove
\[
\boxed{
[x^{17}]\mathcal K=5/12288>0,\qquad
[x^{19}]\mathcal K=-5/294912<0.}
\tag{21}
\]
Both refer to the complete mixed-component remainder at actual cutoffs.

### Exhaustion by support degree

An expectation of a product of W_e vanishes if a prime occurs in precisely
one factor. A nonzero mixed tuple must involve at least two distinct primes.

Mixed tuples of length two vanish by orthogonality. For length three, every
prime in their union must occur at least twice. Choose two primes p,q from
that union. If each occurs twice and their two position sets differ, the
three supports are at least pq, p, and q. If the position sets coincide,
two supports are at least pq and the third is at least three, giving an even
larger sum. If either prime occurs three times, the sum is at least
2pq+p or 2pq+q, also larger. Additional prime factors only increase support
degrees. Thus the sum is at least p+q+pq>=23, and mixed centered third
moments begin no earlier than degree 23.

For length r>=4, choose a prime q>=5 in the union. It must occur at least
twice, so two support indices are at least 5 and all others are at least 3.
The total degree is at least 3r+4. Thus through degree 19:

* The only mixed fourth-moment leading tuple is (3,3,5,5), of degree 16.
  It is multiplied by A_0, whose first degree is one.
* The only mixed fifth-moment leading tuple is (3,3,3,5,5), of degree 19.
  Its cosh multiplier has constant coefficient one.
* Higher orders cannot contribute.

For the fourth-moment tuple, replacing a leading term of F3 or F5 by its
next possible term adds at least 3. Hence its mixed fourth-moment
coefficients at degrees 17 and18 vanish. A mixed component W15 also cannot
have an effect this early: its first nonzero mixed triple is (3,5,15),
at degree 23. These arguments include the mixed-divisor factors rather than
assuming them absent at all degrees.

### Exact leading mixed moments

The leading random coefficients of W3 F3 and W5 F5 are
\[
U=1/4-I_3,\qquad V=1/6-I_5,
\]
with independent I3,I5. Their needed moments are
\[
\mathbb E U^2=3/16,\quad
\mathbb E V^2=5/36,\quad
\mathbb E U^3=-3/32.
\tag{22}
\]
The mixed fourth-moment coefficient at degree 16 is
6 E(U^2)E(V^2)=5/32. The mixed fifth-moment coefficient at degree 19 is
10 E(U^3)E(V^2)=-25/192.

Also [x]A_0=1 and [x^3]A_0=1/8. Using the exact centered expansion,
\[
[x^{17}]\mathcal K=\frac{5/32}{2^4\,4!}=\frac5{12288},
\]
\[
[x^{19}]\mathcal K
=\frac18\frac{5/32}{2^4\,4!}
 +2\frac{-25/192}{2^5\,5!}
=\frac5{98304}-\frac5{73728}
=-\frac5{294912}.
\]
Thus a full resummation of each repeated component still leaves an actual
mixed remainder with a negative coefficient. This is not a statement about
the sign after adding A_0 and all J_e.

## 6. What remains necessary for this approach

The component-by-component plan fails at its earliest negative cubic
coefficients, even after complete resummation. A uniform local variance
multiplier plus the entire deterministic baseline cannot repair it.
The complete mixed remainder is not nonnegative either.

A successful argument using this decomposition therefore needs a
degree-sensitive allocation from other supports' variance or higher positive
terms, or a different global regrouping. The present results identify why
independent component payments and a positive mixed remainder are insufficient;
they do not replace the missing allocation by another asserted inequality.

## 7. Reproduction and provenance

The checker uses exact rational arithmetic for the two small mean-log edge
coefficients, the numerical constants in the all-support proof, and one
four-state interaction of primes 3 and 5 through the single required cutoff 19.
The support proof above establishes that this interaction is the complete
mixed remainder through degree 19. No complete a19 or coefficient range is
computed, and no general theorem is inferred from the finite calculation.

The input centered-budget report and manifest are read at their frozen
SHA256 identities. Its independent review is bound as provenance, not treated
as independent approval of the new statements here. All earlier packets
remain unchanged. The first-row normalization and orthogonal expansion are
reused; the resummation, all-support negative family, allocation obstruction,
and complete mixed remainder are the new scope of this note.
