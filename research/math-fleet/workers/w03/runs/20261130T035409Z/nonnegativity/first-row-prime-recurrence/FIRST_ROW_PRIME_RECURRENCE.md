# The actual first row: a prime recurrence and two sign obstructions

## Result and scope

The remaining first-row assertion is
\[
a_n:=A_{1,n}=-\mathbb E_{\rm odd}g_n\ge0.
\]
This note does not prove or refute that assertion. It gives an exact coupled
prime-extension recurrence at the actual growing cutoff, identifies its
signed terms, and disproves two possible shortcuts:

* The terms beyond the first dilation term are not all nonnegative. At
  degree \(2p\), the second term is exactly \(-1/[2(p+1)]\), for every
  odd prime \(p\), with all other prime selections retained.
* A positive-association lower bound by the product of the first-row
  means fails already at the actual indices \((3,7)\):
  \[
  A_{3,7}-A_{1,3}A_{1,7}=-3/2048<0.
  \]
  The entry \(A_{3,7}=215/24576\) itself is positive.

There is also a uniform conditional sign reversal under adding any odd
prime. The proof explicitly retains the mixed-divisor factors. Omitting
them changes the first-row coefficient at their first possible degree.
No coefficient range is searched, and no full-sign, novelty, or Lean
claim is made. This is a specific refinement of the previously recorded
Gram and correlation limitations, not a claim that those general
limitations are new.

## 1. Exact normalization, including prime two

Use the definitions in the frozen complete-mean-operator report. For a
squarefree odd integer \(d\), put
\[
R_d(x)=\prod_{e\mid d}(1-x^e)^{\mu(e)},\qquad
G_d=R_d^{1/2}-R_d^{-1/2}.
\]
All powers are constant-one formal binomial powers over \(\mathbb Q\).
Define the pointwise series
\[
\mathcal A_d=-G_d=R_d^{-1/2}-R_d^{1/2},\qquad
\mathcal B_d=(R_d^{-1/2}+R_d^{1/2})/2,
\]
with coefficients \(a_j(d)\) and \(\beta_j(d)\), respectively.
The letter \(\mathcal B\) here is a half-cosh series, not the catalogue
quantity \(b(n,q)\).

For a finite set \(S\) of odd primes, choose each prime \(p\in S\)
independently with probability \(1/(p+1)\), and let \(D\) be the product
of the selected primes. Write \(a_n^S=\mathbb E_S a_n(D)\) and
\(\beta_n^S=\mathbb E_S\beta_n(D)\). At degree \(n\), the actual value
uses \(S=\{p\le n:p\text{ odd prime}\}\). Adding primes greater than
the degree changes neither coefficient, by
\[
R_{dp}(x)=R_d(x)/R_d(x^p)\quad(p\nmid d).
\tag{1}
\]
Thus these are stabilized degree-complete coefficients, not coefficients
far beyond a fixed finite modulus.

The pointwise initial coefficients, valid for every odd \(d\), are
\[
a_0=0,\quad a_1=1,\quad a_2=1/2,\qquad
\beta_0=1,\quad\beta_1=0,\quad\beta_2=1/8.
\tag{2}
\]
Since \(g_1(d)=-1\) and \(\gcd(1,n)=1\), the odd completed kernel has
\(A_{1,n}=a_n\); there are no omitted odd higher-power terms.
The reviewed full two-adic identity gives
\[
\Gamma_{1,n}=\frac{2+(-1)^{n+1}}3\,a_n.
\tag{3}
\]
The factor is one for odd \(n\), and \(1/3\) for even \(n\).
Consequently first-row positivity in the odd and full kernels is
equivalent. No higher power of two can occur when the first index is one.
Other entries and their anti-diagonal sum still need separate control.

## 2. Coupled prime-extension identities

From (1), ordinary multiplication of the two half-powers gives
\[
\boxed{\mathcal A_{dp}(x)=
\mathcal A_d(x)\mathcal B_d(x^p)
-\mathcal B_d(x)\mathcal A_d(x^p),}
\tag{4}
\]
\[
\boxed{\mathcal B_{dp}(x)=
\mathcal B_d(x)\mathcal B_d(x^p)
-\tfrac14\mathcal A_d(x)\mathcal A_d(x^p).}
\tag{5}
\]
These are pointwise identities for every squarefree odd \(d\) with
\(p\nmid d\); no sign, independence between series coefficients, or
coefficient-factorization assumption is present.

Let \(p\notin S\). Averaging the two alternatives with probabilities
\(p/(p+1)\) and \(1/(p+1)\), and separating the constant term in the
substituted series, yields
\[
\boxed{
a_n^{S\cup\{p\}}-a_n^S=
\frac1{p+1}\sum_{m=1}^{\lfloor n/p\rfloor}
\mathbb E_S\{a_{n-pm}\beta_m-\beta_{n-pm}a_m\}.}
\tag{6}
\]
Similarly,
\[
\boxed{
\beta_n^{S\cup\{p\}}-\beta_n^S=
\frac1{p+1}\sum_{m=1}^{\lfloor n/p\rfloor}
\mathbb E_S\{\beta_{n-pm}\beta_m-\tfrac14a_{n-pm}a_m\}.}
\tag{7}
\]
Both products inside an expectation are evaluated at the same \(D\).
Replacing them by products of means is not justified.

### The exact first and second terms

For \(p\le n<2p\), (2) reduces (6) to
\[
a_n^{S\cup\{p\}}-a_n^S=-\beta_{n-p}^S/(p+1).
\tag{8}
\]
No sign of \(\beta_{n-p}^S\) is assumed. At the next two degrees,
\[
a_{2p}^{S\cup\{p\}}-a_{2p}^S
=-\{\beta_p^S+1/2\}/(p+1),
\tag{9}
\]
\[
a_{2p+1}^{S\cup\{p\}}-a_{2p+1}^S
=\{1/8-\beta_{p+1}^S\}/(p+1).
\tag{10}
\]
In (9) the \(m=2\) term is the deterministic number
\(-a_2/(p+1)=-1/[2(p+1)]\). In (10) it is
\(a_1\beta_2/(p+1)=1/[8(p+1)]\).
These statements hold with every other relevant odd prime already in
\(S\), as well as in an increasing-prime construction.

The term \(m=2\) means the second coefficient in the substituted series
in (4). It is not a claim about a divisor \(p^2\) in the completed kernel;
the first row has no such extra dilation terms.

There are exact lower-degree completion checks. Adding \(p\) first
changes \(\mathcal B\) at degree \(p+1\), by
\(-1/[4(p+1)]\) after averaging, from (7). Therefore when \(S\) contains
all other relevant primes,
\[
\beta_p^S=\beta_p,\qquad
\beta_{p+1}^S=\beta_{p+1}+1/[4(p+1)].
\tag{11}
\]
These formulas retain the actual normalization rather than silently
replacing a forced or excluded prime by an unconditioned one.

## 3. Uniform conditional sign reversal

Set \(d=1\), and for \(n\ge1\) write
\[
c_n=\binom{2n-2}{n-1}/4^{n-1}.
\]
Then
\[
\mathcal A_1=x(1-x)^{-1/2},\qquad
a_n(1)=c_n,\qquad
\beta_n(1)=\frac{n-1}{2n}c_n.
\tag{12}
\]
Formula (6), or its pointwise precursor, gives
\[
a_p(p)-a_p(1)=-1,\qquad
a_{2p+1}(p)-a_{2p+1}(1)=1/8-\beta_{p+1}(1).
\tag{13}
\]
For \(n\ge2\),
\[
\frac{\beta_{n+1}(1)}{\beta_n(1)}
=\frac{n(2n-1)}{2(n^2-1)}.
\]
This equals one at \(n=2\) and is strictly less than one for \(n>2\).
In particular, for every odd prime \(p\ge3\),
\[
\beta_{p+1}(1)\le\beta_4(1)=15/128<1/8,
\]
so the second difference in (13) is at least \(1/128>0\).
Adding the same prime therefore lowers one first-row coefficient and
raises another.

This is also a conditional covariance obstruction in the actual finite
Bernoulli model. Condition on every other prime through \(2p+1\) being
absent, an event of strictly positive probability. The remaining
indicator \(I_p\) has probability \(1/(p+1)\). Using \(g=-a\), (13) gives
\[
\operatorname{Cov}(g_p,g_{2p+1}\mid\text{all other primes absent})
=\frac{p}{(p+1)^2}\{\beta_{p+1}(1)-1/8\}<0.
\tag{14}
\]
Hence there is no common coordinate-monotonicity direction for all
coefficient functions to which a positive-association argument could
be applied. This does not show their completed expectations are negative.

## 4. An unconditional actual-cutoff covariance

At degree seven the relevant odd primes are exactly \(3,5,7\). Their
indicators are independent with probabilities \(1/4,1/6,1/8\).
Since every product of two distinct such primes exceeds seven,
\[
R_D(x)\equiv
\frac{1-x}{(1-x^3)^{I_3}(1-x^5)^{I_5}(1-x^7)^{I_7}}
\pmod{x^8}.
\]
Expanding the half-powers, including every term through degree seven,
gives
\[
g_3=-3/8+I_3,\qquad
g_7=-231/1024-I_3/128+I_5/8+I_7.
\tag{15}
\]
For the \(I_3\) coefficient at degree seven, the first substituted
coefficient contributes \(\beta_4(1)=15/128\), and the second contributes
\(-1/8\), leaving \(-1/128\). There are no cross products between the
prime-three correction and either other correction at these degrees.

Taking expectations in (15) proves
\[
a_3=1/8,\quad a_7=251/3072,\quad
A_{3,7}=\mathbb E(g_3g_7)=215/24576>0,
\]
\[
\boxed{A_{3,7}-a_3a_7=-3/2048.}
\tag{16}
\]
Here \(\gcd(3,7)=1\), so no odd higher-power term has been omitted.
Both indices are odd, so prime two leaves their product unchanged.
Thus the same identity holds for the full completed kernel:
\[
\boxed{\Gamma_{3,7}-\Gamma_{1,3}\Gamma_{1,7}=-3/2048.}
\tag{17}
\]
It refutes a product-of-means lower bound, not entrywise nonnegativity.
The covariance matrix may have a negative off-diagonal entry while
remaining positive semidefinite.

For a direct actual-completion comparison, removing prime three from
the degree-seven average gives \(a_7^{\{5,7\}}=245/3072\).
Restoring it increases \(a_7\) by \(1/512\), whereas restoring it at
degree three decreases \(a_3\) by \(1/4\).

## 5. Why mixed-divisor terms cannot be discarded

For two distinct odd primes,
\[
R_{pq}=\frac{(1-x)(1-x^{pq})}{(1-x^p)(1-x^q)}.
\tag{18}
\]
Keeping the two single-prime denominator factors but dropping
\(1-x^{pq}\) would be a different series. At the first affected degree
\(pq\), putting the omitted factor back raises the coefficient of
\(\mathcal A\) by exactly one, since every relevant series has constant
term one. Its contribution to the normalized two-prime mean is
\(1/[(p+1)(q+1)]\).

More generally, for squarefree odd \(e>1\), the newly active factor
\((1-x^e)^{\mu(e)}\) changes \([x^e]\mathcal A\) by \(\mu(e)\)
relative to deleting only that factor. If all proper factors are
retained, averaging gives the signed correction
\[
\frac{\mu(e)}{\prod_{p\mid e}(p+1)}.
\tag{19}
\]
At this first degree, other factors have constant term one and cannot
alter the correction. Thus the pair correction is positive and the
three-prime correction is negative. Formula (19) concerns the
comparison which deletes that one mixed factor; it is not the entire
coefficient nor the entire effect of adjoining its primes.
Equations (4)--(7) automatically retain all these mixed factors.

## 6. A precise remaining aggregate budget

Let \(S_{<p}\) contain the odd primes less than \(p\), and define
\[
\mathcal D_{r,s}^{S}
=\mathbb E_S(a_r\beta_s-\beta_r a_s).
\]
It is antisymmetric in \(r,s\). Starting with the empty selection set
and adding the actual primes in increasing order, (6) telescopes to
\[
\boxed{
a_n=c_n-\sum_{\substack{p\le n\\p\ {\rm odd\ prime}}}
\frac{\beta_{n-p}^{S_{<p}}}{p+1}
+\sum_{\substack{p\le n\\p\ {\rm odd\ prime}}}\frac1{p+1}
\sum_{m=2}^{\lfloor n/p\rfloor}
\mathcal D_{n-pm,m}^{S_{<p}}.}
\tag{20}
\]
An empty inner sum is zero. This is an exact finite budget at each
actual cutoff. A proof that the two sums on the right together are
at least \(-c_n\) would prove first-row nonnegativity. More explicitly,
if \(T_{p,m}=\mathcal D_{n-pm,m}^{S_{<p}}/(p+1)\), the exact condition is
\[
\sum_{p,m}\max(0,-T_{p,m})
\le c_n+\sum_{p,m}\max(0,T_{p,m}),
\tag{21}
\]
where the sum now includes \(m=1\).

No unproved sign of \(\beta\), no independence of its coefficients from
\(a\), and no positivity of the higher terms has been inserted.
This is a structural reduction, not a demonstrated simpler sign
problem: (9), (14), and (19) identify obstacles to three tempting
ways of proving its missing inequality. The positive semidefinite
kernel representation does not by itself control this antisymmetric
prime-extension budget.

## 7. Reproducibility and provenance

The compact checker uses only the eight squarefree divisors of
\(3\cdot5\cdot7\), degrees at most seven, exact rational arithmetic, and
literal divisor sums for the logarithm of \(R_d\). It checks (15)--(17),
the actual prime-three completion difference, and (4)--(7) through the
needed cutoff. It is not a range scan and does not compute any new
large kernel entry.

The manifest binds this proof, the checker, its result, and the frozen
complete-mean-operator and entrywise-quarter source reports. The
universal claims above are proved symbolically; eight finite rows do
not establish those claims. This packet is ordinary mathematics and
bounded exact arithmetic, not kernel verification or an independent
review of its own author.
