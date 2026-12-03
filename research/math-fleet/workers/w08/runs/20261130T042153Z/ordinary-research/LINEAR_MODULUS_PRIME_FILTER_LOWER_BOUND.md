# A linear modulus cost for the growing prime filter

This short addendum replaces the quadratic modulus penalty in the preceding
construction by a linear one. The resulting growing cutoff has twice the
previous leading coefficient. All earlier frozen notes remain unchanged.
This is an ordinary mathematical proof, not a Lean or conjecture verdict.

Fix a width \(L\ge3\) and a prime \(p<L\). The window is
\(W_L(n)=\prod_{j=0}^{L-1}(n-j)\) for \(n\ge L\). Retain
\[
V_p(n)=v_p\binom{2n}{n},\qquad
E=2\lfloor\log_p(L-1)\rfloor+1,
\]
\[
\mathcal H_{L,p}
=\{n=p^e q:e\ge E,\ q\ge1,\ p\nmid q,\ V_p(q)=e\}.
\]
The general finite-filter theorem already proves that every member passes
all individual shifted \(p\)-tests and fails whole-window payment at \(p\).
It also supplies constants \(c_{L,p}>0\), \(d_{L,p}\ge1\), independent
of any modulus or residue, such that
\[
\#\bigl(\mathcal H_{L,p}\cap[1,p^d)\bigr)
\ge c_{L,p}\lambda_p^d\quad(d\ge d_{L,p}).
\tag{1}
\]
Here
\[
\lambda_2=\frac{1+\sqrt5}{2},\qquad
\lambda_p=\frac{h+\sqrt{h^2+4p}}2\quad(p=2h+1\text{ odd}),\qquad
\sigma_p=\log_p\lambda_p.
\]

## 1. Subset sums of units cover a cyclic group

**Lemma.** If \(u_0,\ldots,u_{M-2}\) are any \(M-1\) units modulo
\(M\ge2\), their subset sums cover every residue modulo \(M\).
The units need not be distinct, and \(M\) need not be prime.

**Proof.** Start with \(A_0=\{0\}\), and successively form
\[
A_{i+1}=A_i\cup(A_i+u_i).
\]
Suppose \(A_i\) is nonempty and proper. If its cardinality did not increase,
then \(A_i+u_i\subseteq A_i\). Translation preserves cardinality,
so equality would hold. Iterating that equality from any element of \(A_i\)
puts every translate by a multiple of \(u_i\) in \(A_i\). A unit modulo
\(M\) generates the whole additive cyclic group, contradicting properness.
Thus the cardinality grows by at least one until it reaches \(M\).
After \(M-1\) steps all residues are present. These sets are exactly the
successive subset-sum sets. \(\square\)

## 2. Odd primes: a penalty of \(M\) digits

Let \(p\) be odd and \(M\ge2\) be coprime to \(p\). Apply the lemma
to the units \(p^{i+1}\), \(0\le i<M-1\). The blocks
\[
b_I=\sum_{i\in I}p^{i+1},\qquad I\subseteq\{0,\ldots,M-2\},
\]
represent every residue modulo \(M\). Each has only zero-or-one digits,
a zero units digit, and \(0\le b_I<p^M\). Therefore
\[
V_p(b_I)=0,\qquad v_p(2b_I+1)=0.
\tag{2}
\]
This includes the zero block, with \(V_p(0)=0\). For each residue, fix
the least eligible block, making all choices deterministic.

Given \(n=p^e q\in\mathcal H_{L,p}\), \(n<p^d\), and a target
class \(a\bmod M\), choose such a block with
\[
b\equiv(a-n)(p^d)^{-1}\pmod M.
\]
Set \(n'=n+p^d b\). Writing \(t=d-e\ge1\), its quotient is
\(q+p^t b\), which remains a \(p\)-unit. The checked block identity and
(2) give
\[
V_p(q+p^t b)=V_p(q)=e.
\]
This also holds when the lower block emits an outgoing carry; its boundary
correction is zero by (2). Thus \(n'\in\mathcal H_{L,p}\), and
\[
n'\equiv a\pmod M,\qquad
n'<p^{d+M},\qquad n'\bmod p^d=n.
\tag{3}
\]
The last formula proves injectivity. The digit penalty is \(B=M\),
including at \(p=3\); no multiplicative period is needed.

## 3. Binary: a penalty of \(3(M-1)\) digits

Let \(p=2\) and let \(M\ge3\) be odd. Put \(\Delta=M-1\).
For \(I\subseteq\{0,\ldots,\Delta-1\}\), choose exactly one bit in
each pair of positions \(2i,2i+1\):
\[
b_I=\sum_{\substack{0\le i<\Delta\\i\notin I}}2^{2i}
     +\sum_{i\in I}2^{2i+1}.
\]
Every block has exactly \(\Delta\) one-bits and is less than
\(2^{2\Delta}\). Moreover
\[
b_I=b_\varnothing+\sum_{i\in I}4^i.
\]
Each \(4^i\) is a unit modulo odd \(M\). The lemma therefore shows that
these fixed-popcount blocks represent every residue modulo \(M\).
Again, fix the least eligible block in each residue class.

For \(n=2^e q\in\mathcal H_{L,2}\), \(n<2^d\), choose a block with
\[
b\equiv(a-2^\Delta n)(2^{d+\Delta})^{-1}\pmod M
\]
and define
\[
n'=2^\Delta n+2^{d+\Delta}b
   =2^{e+\Delta}(q+2^{d-e}b).
\tag{4}
\]
The displayed quotient is odd. Its low and high binary blocks have
disjoint positions, so its one-bit count is \(e+\Delta\). Since the
central-binomial binary valuation equals that count,
\[
V_2(q+2^{d-e}b)=e+\Delta=v_2(n').
\]
The new exponent is still at least \(E\), so \(n'\in\mathcal H_{L,2}\).
Its residue is \(a\), and
\[
n'<2^{d+3\Delta},\qquad
\left(\frac{n'}{2^\Delta}\right)\bmod2^d=n.
\tag{5}
\]
The division is exact. For the height bound, use
\(n<2^d\) and \(b+1\le2^{2\Delta}\) before multiplying by
\(2^\Delta\). Formula (5) proves injectivity with
\(B=3\Delta=3(M-1)\).

For either prime case, \(M=1\) uses the identity map and \(B=0\).
Consequently the uniform bound is now
\[
\boxed{\quad B\le3M.\quad}
\tag{6}
\]

## 4. Uniform count and the larger growing cutoff

For \(X\ge3\) and a positive modulus \(M\) coprime to \(p\), take
\[
d=\lfloor\log_p(X+1)\rfloor-3M.
\]
Whenever \(d\ge d_{L,p}\), (1) and the injections above give
\[
\boxed{\quad
\#\{n\in\mathcal H_{L,p}:n\le X,\ n\equiv a\pmod M\}
\ge\frac{c_{L,p}}{\lambda_p}
 (X+1)^{\sigma_p}\lambda_p^{-3M}.
\quad}
\tag{7}
\]
The constants in this inequality are independent of \(M\) and \(a\).

Retain exactly the sixth note's forcing exponents and coarse constant:
\[
a_r=\max\{2\lfloor\log_r L\rfloor+1,\ v_r(L!)\},\qquad
C_L=\prod_{\substack{r\le L\\r\ {\rm prime}}}r^{a_r}.
\]
For a cutoff \(Y\), its actual forcing modulus omits \(p\):
\[
M_Y=\prod_{\substack{r\le Y\\r\ {\rm prime}\\r\ne p}}r^{a_r}.
\]
The already proved elementary primorial bound gives
\(M_Y\le C_L16^Y\). The residue \(-1\) modulo this modulus pays all
selected individual tests and all selected whole-window tests outside
\(p\), while membership in \(\mathcal H_{L,p}\) provides its individual
tests and its deliberate whole-window failure at \(p\).

For \(X\ge3\), use the increased cutoff
\[
\widetilde Y(X)=
\max\!\left\{2,\left\lfloor
 \frac{\log\log X}{2\log16}\right\rfloor\right\}.
\tag{8}
\]
Unbased logarithms are natural. For all sufficiently large \(X\), the
maximum with two is inactive, and
\[
M_{\widetilde Y(X)}\le C_L\sqrt{\log X}.
\]
The sufficient height condition in (7) is therefore eventually satisfied.
Applying (7) to the residue \(-1\) gives at least
\[
\boxed{\quad
\frac{c_{L,p}}{\lambda_p}X^{\sigma_p}
\exp\!\left(-3C_L\log(\lambda_p)\sqrt{\log X}\right)
\quad}
\tag{9}
\]
endpoints passing the tests just described.

Choose one fixed prime \(p<L\) attaining
\(\sigma_L=\max_{r<L,\ r\ {\rm prime}}\sigma_r\). Let
\(\widetilde R_L(X)\) count integers \(L\le n\le X\) that pass
every individual shifted test at primes at most \(\widetilde Y(X)\)
and fail whole-window payment at some prime below \(L\).
Its lower bound is (9), and its upper bound remains the unrestricted
\(O_L(X^{\sigma_L})\) error estimate. Hence
\[
\lim_{X\to\infty}\frac{\log\widetilde R_L(X)}{\log X}
=\sigma_L.
\tag{10}
\]
The same conclusion for the endpoint cutoff \(\widetilde Y(n)\)
follows from its monotonicity, exactly as in the sixth note.

## 5. Scope and frozen dependencies

The improvement is a linear modulus penalty and the cutoff (8), whose
leading coefficient is twice that of the sixth note. The lower loss in
(9) is displayed explicitly; no fixed positive \(\Theta\)-constant is
claimed for the growing filter. The failed prime remains below \(L\),
and primes above the cutoff remain uncontrolled. No all-prime governor
run, aligned R4 endpoint, original-priority claim, or catalog closure is
inferred. No further optimization is made here.

The proof uses these unchanged sources:

- GENERAL_FINITE_PRIME_FILTER_SHARPNESS.md, SHA256
  40cb61e550efe589cd5baa9a0cfb7f56e6e38cf85898dcd39a1cabef0d23608a:
  the equality-payment family, cube lower bound, local tests and forcing
  exponents, including the binary carry interpretation.
- GROWING_PRIME_FILTER_LOWER_BOUND.md, SHA256
  27a95dedda899e62aaba4374cd62ee5a3dc2b4053c5225fd46e4f8991c00826c:
  the elementary primorial bound, coarse constant \(C_L\), uniform-height
  method and endpoint-cutoff argument.
- JOINT_CARRY_VALUATION_BOUND.md, SHA256
  030e3e1fe91b521e6de77f264c6e7125b6d0b0823e3951893051f1ace570b95b:
  the unrestricted fixed-prime and total small-prime upper bounds.
