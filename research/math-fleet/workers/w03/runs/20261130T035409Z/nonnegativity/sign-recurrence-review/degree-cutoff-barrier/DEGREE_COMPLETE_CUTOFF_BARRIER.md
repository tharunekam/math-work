# The exact prime cutoff and the limits of a fixed-modulus pole witness

Research date: 2026-11-30 UTC. Repository: `tharunekam/open-math-agents` only. This is an ordinary formal-series and arithmetic argument, not a Lean result, a sign theorem for the actual diagonal, or a claim of novelty. No coefficient range is searched.

## 1. Question and precise result

The reviewed finite-squarefree-average theorem proves that many fixed rational series \(V_L\) have infinitely many negative coefficients. The actual repeated-ones reduction uses a different modulus at each degree. The following result identifies exactly where agreement with that diagonal first ends and explains why the negative tail supplied by the pole certificate cannot simply be moved into the agreement range.

For squarefree \(L\ge1\), write
\[
D(L)=\prod_{p\mid L}(1+1/p),\qquad
F_d(x)=C_d(x)^{-\mu(d)},\qquad
V_L(x)=\frac1{D(L)}\sum_{d\mid L}\frac{F_d(x)}d,
\]
with \(C_1=1-x\) and \(C_d=\Phi_d\) for \(d>1\). Let
\[
a_L(n)=[x^n]V_L(x),\qquad
P_n=\prod_{p\le n}p,\qquad v(n)=[x^n]V_{P_n}(x),
\]
where \(P_0=P_1=1\). Here the prime cutoff includes two. Let \(q=q(L)\) be the least prime not dividing \(L\).

**Exact cutoff theorem.**
\[
\boxed{a_L(n)=v(n)\quad(0\le n<q),\qquad
v(q)=a_L(q)-\frac1{q+1}.}
\tag{1}
\]
Thus \(q\) is the first coefficient at which the fixed series differs from the stabilized diagonal series \(\sum_{n\ge0}v(n)x^n\). The cutoff equality is exact, not only a sufficient range estimate.

**Witness barrier.** For \(L\ge3\),
\[
\boxed{q(L)\le L-1.}
\tag{2}
\]
Consequently, every degree in the pole theorem's guaranteed negative-witness interval \([L+2,2L-1]\) omits at least one prime relevant to that degree. For \(L=P_N\), there is explicitly a prime \(r\mid L-1\) satisfying
\[
N<r\le L-1<m
\tag{3}
\]
for every \(m\) in that interval. Existence of \(r\), not its factorization or numerical value, is all that is needed.

Neither assertion says that *all* negative coefficients of \(V_L\) lie beyond the complete cutoff. In fact, a negative coefficient at \(n<q\) would be a negative diagonal coefficient, and \(a_L(q)\le0\) would imply the strictly negative diagonal value \(v(q)<0\). No such degree is identified here. Adding missing primes does not come with a general sign-repair theorem; at the very first missing prime it lowers the \(V\) coefficient.

## 2. Exact prime extension and the first mismatch

For a prime \(p\nmid d\), the normalized cyclotomic product gives
\[
C_{pd}(x)=\frac{C_d(x^p)}{C_d(x)}.
\]
For squarefree \(d\), \(\mu(pd)=-\mu(d)\), so
\[
F_{pd}(x)=\frac{F_d(x)}{F_d(x^p)}.
\tag{4}
\]
This identity holds for \(p=2\) as well as for odd primes. It is the same inverse channel used in the reviewed aggregate prime-extension packet; no new prime-extension mechanism is claimed.

Every squarefree \(d\) satisfies
\[
F_d(x)=1+x+O(x^2).
\tag{5}
\]
Indeed, in \(C_d=\prod_{e\mid d}(1-x^e)^{\mu(d/e)}\), only \(e=1\) contributes to the linear term, giving \([x]C_d=-\mu(d)\). Raising to \(-\mu(d)\) gives \([x]F_d=\mu(d)^2=1\). This includes \(d=1\).

Separating divisors of \(pL\) into \(d\) and \(pd\), and retaining the full normalizer, gives
\[
V_{pL}(x)=\frac1{D(L)}\sum_{d\mid L}\frac{F_d(x)}d
\frac{p+F_d(x^p)^{-1}}{p+1}.
\tag{6}
\]
By (5), \(F_d(x^p)^{-1}=1-x^p+O(x^{2p})\). Therefore
\[
\boxed{V_{pL}(x)\equiv
\left(1-\frac{x^p}{p+1}\right)V_L(x)\pmod{x^{2p}}.}
\tag{7}
\]
All congruences are in \(\mathbb Q[[x]]\); they make no analytic convergence assumption.

In particular, adjoining or removing a prime \(p>n\) does not change coefficients through degree \(n\). If \(n<q\), every prime at most \(n\) already divides \(L\). Removing the extra primes greater than \(n\) gives \(P_n\), proving the first half of (1).

The squarefree modulus \(qL\) contains every prime at most \(q\), so its degree-\(q\) coefficient is \(v(q)\). Taking degree \(q\) in (7), and using \(a_L(0)=1\), gives the second half of (1). The discrepancy \(-1/(q+1)\) is nonzero. No claim of agreement beyond this first mismatch is needed.

## 3. Why the guaranteed pole witness is degree incomplete

A modulus is degree complete at \(m\) precisely when \(P_m\mid L\), equivalently \(m<q(L)\). If \(L\ge3\), the integer \(L-1\) has a prime divisor \(r\). That prime cannot divide \(L\), since it would then divide their difference one. Hence \(q(L)\le r\le L-1\), proving (2). The small cases are \(q(1)=2\) and \(q(2)=3\); the reviewed pole theorem concerns much larger moduli.

For the specified eight-prime divisor
\[
d_*=141013943161,
\]
the reviewed theorem says that for each squarefree multiple \(L\) there exists some \(m\in[L+2,2L-1]\) with
\[
a_L(m)<-\frac{1999}{2D(L)}.
\tag{8}
\]
For every possible \(m\) in this guaranteed interval, (2) gives \(q(L)<m\). The witness is therefore necessarily outside the initial range in which the fixed coefficient can be identified with the diagonal coefficient.

If \(L=P_N\), any prime divisor \(r\) of \(L-1\) is greater than \(N\), because every prime at most \(N\) divides \(L\). This proves (3) and supplies an omitted relevant prime without a search. It does not identify which prime changes the eventual sign or how large the total completion correction is.

This conclusion is about the witness provided by (8). The pole proof neither locates the first negative coefficient nor excludes an earlier negative degree. In particular, (2) is not a proof of diagonal nonnegativity.

## 4. The precise polynomial correction when reducing a tail degree

Periodicity alone also does not move the negative witness to a small degree of the same \(V_L\). Define the polynomial part
\[
\Pi_L(x)=\frac1{D(L)}
\sum_{\substack{e\mid L\\\mu(e)=-1}}\frac{\Phi_e(x)}e
\tag{9}
\]
and the reciprocal part
\[
R_L(x)=\frac1{D(L)}
\sum_{\substack{e\mid L\\\mu(e)=1}}\frac{C_e(x)^{-1}}e.
\tag{10}
\]
Then \(V_L=\Pi_L+R_L\). Every polynomial summand in (9) has degree less than \(L\). For each reciprocal summand, \((1-x^L)/C_e(x)\) is a polynomial of degree less than \(L\). For \(e=1\) this is \(1+x+\cdots+x^{L-1}\); for \(e>1\), use \(e\mid L\) and \(\Phi_e\mid1-x^L\). Thus \(R_L=B_L/(1-x^L)\) for a polynomial \(B_L\) of degree less than \(L\), and its coefficients are \(L\)-periodic from degree zero.

It follows that for every \(k\ge1\) and \(0\le j<L\),
\[
\boxed{a_L(kL+j)=a_L(j)-[x^j]\Pi_L(x).}
\tag{11}
\]
The finite-modulus pole argument detects this periodic reciprocal part; it loses the polynomial part because multiplying a polynomial by \(1-t\) makes its radial limit zero.

Combining (11) with the exact cutoff theorem gives, for \(j<q\),
\[
\boxed{v(j)=a_L(L+j)+[x^j]\Pi_L(x).}
\tag{12}
\]
For \(L\ge3\), the endpoint \(j=q<L\) has the slightly different correction
\[
v(q)=a_L(L+q)+[x^q]\Pi_L(x)-\frac1{q+1}.
\tag{13}
\]
Consequently, even if a negative tail residue were localized below the first omitted prime, its transfer to the diagonal would still require control of the polynomial term. For example, if (8) were known at a residue \(j<q\), then it would imply
\[
v(j)<[x^j]\Pi_L(x)-\frac{1999}{2D(L)},
\]
not automatically \(v(j)<0\). A bound \([x^j]\Pi_L\le1999/(2D(L))\) would suffice for that additional conclusion, but is not supplied by the pole certificate. No such bound or residue localization is asserted here.

The correction is substantive even at the simplest coefficients. With
\[
\rho(L)=\prod_{p\mid L}\frac{p-1}{p+1},
\]
the parity split of the divisor weights gives, for \(L>1\),
\[
[x^0]\Pi_L=[x^1]\Pi_L=\frac{1-\rho(L)}2>0,
\quad a_L(0)=a_L(1)=1,
\]
whereas
\[
a_L(L)=a_L(L+1)=\frac{1+\rho(L)}2.
\]
Thus \(V_L\) itself is not periodic from degree zero. The positive first two tail residues also agree with the finite-pole theorem's exclusion of residues zero and one from its negative witness.

## 5. What pole data can and cannot determine

There is a basic finite-prefix invariance behind (11). If \(A(x)=\sum a_nx^n\) is any one of these rational series and \(b_0,\ldots,b_N\) are prescribed real numbers, then
\[
\widetilde A(x)=A(x)+\sum_{j=0}^N(b_j-a_j)x^j
\]
has precisely that prescribed finite prefix and exactly the same radial pole limits, eventual coefficients, and periodic-tail negative mass. Therefore radial pole data alone cannot determine an arbitrary finite initial prefix. This does not assert that the modified series remains in the cyclotomic family; it states precisely which information is absent from a pole-only argument.

For the actual family, the preceding identities give three concrete remaining requirements for a diagonal consequence: locate a suitable negative residue in a degree-complete range, control the polynomial correction there, and, outside that range, account for the missing-prime completion. None is accomplished merely by increasing the pole amplitude. A negative stabilized \(V\) coefficient would in turn concern the repeated-ones block, not by itself the complete catalogue value or the quarter inequality.

The outcome is a rigorous barrier for the existing fixed-modulus witness and an exact interface for any future localization argument. It is not a theorem that the diagonal is nonnegative, a theorem that all finite-modulus negatives omit a relevant prime, or a theorem that completion repairs their signs.

## 6. Provenance and overlap

The coefficient stabilization and \(F_{pd}=F_d/F_d(x^p)\) mechanism are already present in the same-repository w07 repeated-ones reduction and the reviewed prime-extension packet. The finite \(V\) theorem already separates its polynomial part from its periodic reciprocal tail. This note combines those established facts into the first-mismatch formula (1), the explicit omitted-prime witness (3), and the transfer corrections (12)--(13). It does not rebrand the Fourier obstruction or recompute its certificate.

Inputs are bound in `SOURCE_BINDING.json`:

- w07, `REPEATED_ONES_AND_CORRELATION_BARRIERS.md`, commit `75fe60b44c9b73913f62e6a7142aade8dd1f9cc0`, blob `8f59cecca33508c9165bd4ac20875608c3406482`; the exact local snapshot is retained in the finite-average packet.
- w10, `FINITE_MODULUS_OBSTRUCTION.md`, commit `96c1569854090874e2fe296785bb217dbc508f45`, blob `c122a7dc9869613d92bfe1e3cecd7e3921570271`; its existing Fourier method is credited, without replaying the earlier ten-prime certificate.
- The reviewed `PRIME_EXTENSION_IDENTITY.md` (and its documented readable display copy).
- The reviewed `FINITE_SQUAREFREE_AVERAGE_OBSTRUCTION.md`.

This lane does not attempt the separately owned growing-cutoff prime-block compensation, the \(U/V\) diagonal balance, or a new positivity theorem. No remote source or workflow is modified.
