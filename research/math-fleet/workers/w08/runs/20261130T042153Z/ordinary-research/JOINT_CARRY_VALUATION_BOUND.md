# Joint carry and valuation counting sharpens the governor-run transfer

This is an ordinary mathematical derivation based on the checked boundary-carry
identity in the selected repository. It gives an exact recurrence, an explicit
finite-height bound, and a smaller sufficient growth exponent for the
governor-run route. It is not a Lean verdict or an endpoint-existence theorem.
The already accepted qualitative small-prime density statement is not claimed
again as a new catalog result.

## 1. Result and its precise scope

Write
\[
C(n)=\binom{2n}{n},\qquad V_p(n)=v_p(C(n)),\qquad
W_L(n)=\prod_{j=0}^{L-1}(n-j).
\]
Fix \(L\ge3\), and let
\[
B_L(X)=\#\{L\le n\le X:\ \exists\text{ prime }p<L,\ 
                 V_p(n)<v_p(W_L(n))\}.
\]
This counts the unrestricted small-prime failures, before imposing any governor
conditions. Define
\[
\lambda_2=\frac{1+\sqrt5}{2},\qquad
\lambda_p=\frac{h+\sqrt{h^2+4p}}2
\quad(p=2h+1\text{ odd}),
\]
\[
\sigma_p=\log_p\lambda_p,\qquad
\sigma_L=\max_{\substack{p<L\\p\ {\rm prime}}}\sigma_p.
\]
Then \(1<\lambda_p<p\), and
\[
B_L(X)=O_L(X^{\sigma_L}).
\tag{1}
\]
Sections 4–6 give explicit constants and exact integer finite-height bounds.
The matching lower bound in Section 8 concerns this unrestricted set only:
in fact \(B_L(X)=\Theta_L(X^{\sigma_L})\).

Let \(G_L(X)\) count endpoints \(n\in[L,X]\) for which every \(n-j\), \(j<L\),
is a governor number, meaning \((n-j)\mid C(n-j)\). The previously checked
transfer pays every prime \(p\ge L\) at such endpoints. Consequently
\[
\#\{L\le n\le X:W_L(n)\mid C(n)\}
\ \ge\ G_L(X)-B_L(X).
\tag{2}
\]
Thus the condition \(G_L(X)/X^{\sigma_L}\to\infty\) along unbounded heights
would supply infinitely many full-window witnesses. No such governor-run
lower bound is proved here.

For \(L=19\), the exceptional primes are \(2,3,5,7,11,13,17\). Exact algebraic
certificates supplied separately by the root agent establish
\[
\sigma_{19}=\log_{17}(4+\sqrt{33})
 =0.8035785434\ldots<\frac{201}{250}=0.804.
\tag{3}
\]
The previous coarse transfer exponent was
\(1-\log(6/5)/\log36=0.9491\ldots\). Formula (3) improves the required
quantitative input; it does not provide that missing input. For \(L=1,2\),
there are no primes \(p<L\), and the earlier exact inclusion \(G_L\subseteq W_L\)
needs no exceptional set.

## 2. The word convention: padded quotients at a fixed ambient height

For a prime \(p\), a *unit word of length \(t\ge1\)* means a base-\(p\)
digit string of exactly \(t\) digits, read from low to high, whose first digit
is nonzero. Its higher digits may be zero. It represents a positive integer
\(q<p^t\) with \(p\nmid q\), padded to length \(t\). Let its cost be
\[
\operatorname{cost}(t,q)=t+V_p(q).
\]
Let \(a_p(m)\) count these padded words of cost \(m\), allowing every
length \(t\ge1\), and set
\[
S_p(D)=\sum_{0\le m\le D}a_p(m),
\]
with \(S_p(D)=0\) if \(D<0\).

These are not counts of canonical representations. The same integer \(q\)
at two padded lengths is two different words. This is exactly what is needed
for endpoint counting: for a fixed ambient cube \(1\le n<p^d\), write
\[
e=v_p(n),\qquad q=n/p^e,\qquad t=d-e.
\]
When \(e\ge1\), the data \((t,q)\), padded to length \(t\), recover the unique
endpoint \(n=p^{d-t}q\). Distinct padding lengths therefore give distinct
endpoints even if the quotient integer is the same.

For example, at \(p=2,d=4\), the word representing \(q=1\) at length one
has cost two and gives \(n=8\). The same quotient padded to length two has
cost three and gives \(n=4\). Both endpoints fail the binary payment test.

Multiplication by \(p^e\) adds no carry, so the checked block identity at
offset zero gives \(V_p(n)=V_p(q)\). The failure \(V_p(n)<e\) is therefore
equivalent to
\[
t+V_p(q)\le d-1.
\]
Conversely every padded unit word of cost at most \(d-1\) has \(t\le d-1\),
so \(e=d-t\ge1\) and gives an endpoint in this cube with exactly that valuation.
We have the exact formula
\[
\#\{1\le n<p^d:V_p(n)<v_p(n)\}=S_p(d-1).
\tag{4}
\]

## 3. Exact generating functions and recurrences

For odd \(p=2h+1\), the first nonzero digit has \(h\) choices giving outgoing
carry zero and \(h\) choices giving outgoing carry one. At later digits, the
numbers of choices are
\[
\begin{pmatrix}h+1&h\\h&h+1\end{pmatrix},
\]
with the row recording the incoming carry and the column the outgoing carry.
Every digit contributes one unit to the cost, and an outgoing carry contributes
one more. Thus the first-digit row and later-digit matrix are
\[
u_p(x)=(hx,hx^2),\qquad
M_p(x)=
\begin{pmatrix}(h+1)x&hx^2\\hx&(h+1)x^2\end{pmatrix}.
\]
Summing over all lengths gives the formal power series
\[
F_p(x)=\sum_{m\ge0}a_p(m)x^m
 =u_p(x)(I-M_p(x))^{-1}\binom11
 =\frac{hx(1+2x)}{1-hx-px^2}.
\tag{5}
\]
In the intermediate algebra the determinant factors as
\((1-x)(1-hx-px^2)\); the numerator has the same \(1-x\) factor.

For \(p=2\), the first unit digit is one and creates a carry. Each subsequent
digit has one choice for each outgoing carry, independently of the incoming
state. Therefore
\[
F_2(x)=\frac{x^2}{1-x-x^2}.
\tag{6}
\]
The corresponding canonical-word generating function is
\((1-x)F_p(x)\): every canonical word has exactly one extension by each
number of high zero digits, and these extensions add length without adding
carries. Equations (4)–(6) use the padded convention throughout.

For odd \(p\), the exact recurrence is
\[
a_p(0)=0,\qquad a_p(1)=h,\qquad a_p(2)=h(h+2),
\]
\[
a_p(m)=h\,a_p(m-1)+p\,a_p(m-2)\quad(m\ge3).
\tag{7}
\]
For \(p=2\), the initial values are \(0,0,1\), followed by
\[
a_2(m)=a_2(m-1)+a_2(m-2)\quad(m\ge3).
\tag{8}
\]
In particular, if the Fibonacci numbers satisfy \(F_0=0,F_1=1\), then
the count in (4) for \(p=2,d\ge1\) is exactly \(F_d-1\).

The positive root governing (7) is \(\lambda_p\), and the one governing
(8) is \(\lambda_2\). Direct comparison of the initial values with
\(\lambda_p^m\), followed by induction in the recurrence, gives
\[
a_p(m)\le\lambda_p^m,\qquad
S_p(D)\le\frac{\lambda_p^{D+1}}{\lambda_p-1}\quad(D\ge0).
\tag{9}
\]
For odd \(p\), \(\lambda_p>h+1\); the first two positive recurrence values
also give a positive constant lower bound \(a_p(m)\ge c_p\lambda_p^m\)
by the same induction. For \(p=2\), start that lower-bound induction at
indices two and three. Thus \(S_p(D)=\Theta_p(\lambda_p^D)\) for large \(D\).

## 4. A critical weighted carry estimate with an explicit constant

Define
\[
\mu_2=1,\qquad
\mu_p=\frac{p-\lambda_p}{h}\quad(p=2h+1\text{ odd}).
\]
Then \(0<\mu_p\le1\). For odd \(p\), put
\[
T_p(z)=
\begin{pmatrix}h+1&hz\\h&(h+1)z\end{pmatrix}.
\]
Direct substitution using \(p=2h+1\) and
\(\lambda_p^2=h\lambda_p+p\) proves
\[
T_p(1/\lambda_p)\binom1{\mu_p}
 =\lambda_p\binom1{\mu_p}.
\]
All entries are nonnegative, and the vector of two ones is componentwise at
most \(\mu_p^{-1}(1,\mu_p)^T\). Starting in carry state zero therefore gives
\[
\sum_{0\le n<p^d}\lambda_p^{-V_p(n)}
\le\frac{\lambda_p^d}{\mu_p}.
\tag{10}
\]
For \(p=2\), the weighted matrix has both rows \((1,1/\lambda_2)\).
Their common row sum is \(\lambda_2\), so (10) holds with equality and
\(\mu_2=1\).

Let
\[
A_p(d,R)=\#\{0\le n<p^d:V_p(n)<R\}
\]
for integer \(R\ge0\). If \(R=0\), this count is zero. Otherwise, each counted
term has weight at least \(\lambda_p^{-(R-1)}\), and (10) yields
\[
A_p(d,R)\le\frac{\lambda_p^{d+R-1}}{\mu_p}.
\tag{11}
\]
This avoids a polynomial-loss estimate for the bounded-carry part.

## 5. From exact term valuations to full-window failure

Fix \(p\), and write
\[
\kappa=\kappa_{p,L}=v_p((L-1)!),\qquad
e_0=\min\{e\ge1:p^e>L-1\},\qquad
R=\kappa+e_0-1.
\]
For \(n\ge L\), let
\[
e=\max_{0\le j<L}v_p(n-j).
\]
The previously established valuation-cost bound is
\[
v_p(W_L(n))\le e+\kappa.
\tag{12}
\]
For completeness, choose a maximizing offset \(j\). For \(i\ne j\),
\(v_p(n-i)\le v_p(|j-i|)\): if the latter valuation is less than \(e\),
the ultrametric equality gives it exactly; otherwise maximality gives the
inequality. Summing over \(i\ne j\) gives
\[
v_p(W_L(n))\le e+v_p(j!)+v_p((L-1-j)!)\le e+\kappa,
\]
the final inequality following from the integer binomial coefficient
\(\binom{L-1}{j}\). This also explains why the fixed constant is a factorial
valuation, rather than a sum of separately uncontrolled high valuations.

Suppose \(n<p^d\) and payment at \(p\) fails.

If \(e<e_0\), (12) implies \(V_p(n)<R\), so these endpoints are included in
\(A_p(d,R)\).

If \(e\ge e_0\), choose a maximizing offset \(j\), and write
\[
n=p^e q+j,\qquad p\nmid q.
\]
Because \(n\ge L>j\), the quotient \(q\) is positive. Because
\(p^e>L-1\ge j\), the checked boundary identity applies and gives
\[
V_p(n)=V_p(j)+V_p(q)
 +\left\lfloor\frac{2j}{p^e}\right\rfloor v_p(2q+1)
\ge V_p(q).
\tag{13}
\]
No assumption \(2j<p^e\) is needed: the correction is nonnegative.
Also \(q<p^{d-e}\). Pad the quotient to length \(t=d-e\ge1\).
Failure and (12) imply
\[
t+V_p(q)\le d+\kappa-1.
\]
For each fixed offset \(j\), this is an injection into the padded words
counted by \(S_p(d+\kappa-1)\), since \(e=d-t\) and \(n=p^e q+j\)
are recovered from the word. Taking a union over the \(L\) offsets proves
\[
\boxed{\ 
\#\{L\le n<p^d:V_p(n)<v_p(W_L(n))\}
\le A_p(d,R)+L\,S_p(d+\kappa-1).\ }
\tag{14}
\]
The injection does not identify different padding lengths, and does not
silently assume the original quotient was written canonically.

## 6. Explicit constants and arbitrary-height bounds

Define
\[
C_{p,L}=
\begin{cases}
0,&R=0,\\
\lambda_p^{R-1}/\mu_p,&R\ge1
\end{cases}
\quad+\quad\frac{L\lambda_p^\kappa}{\lambda_p-1}.
\tag{15}
\]
Equations (9), (11), and (14) give, for every \(d\ge1\),
\[
\#\{L\le n<p^d:V_p(n)<v_p(W_L(n))\}
\le C_{p,L}\lambda_p^d.
\tag{16}
\]
For \(X\ge L\), choose the least positive \(D_p\) with \(X<p^{D_p}\).
Then \(p^{D_p-1}\le X\), so
\[
\lambda_p^{D_p}\le\lambda_p X^{\sigma_p}.
\]
Thus an explicit version of (1) is
\[
B_L(X)\le
\sum_{\substack{p<L\\p\ {\rm prime}}}
\lambda_p C_{p,L}X^{\sigma_p}
\le
\left(\sum_{\substack{p<L\\p\ {\rm prime}}}
\lambda_p C_{p,L}\right)X^{\sigma_L}.
\tag{17}
\]
All constants depend only on the fixed width.

For exact finite-height integer certificates, use the sharper unevaluated
form (14):
\[
Q_L(X)=\min\!\left(
X-L+1,\
\sum_{\substack{p<L\\p\ {\rm prime}}}
\bigl[A_p(D_p,R_p)+L S_p(D_p+\kappa_{p,L}-1)\bigr]\right).
\tag{18}
\]
The carry histogram for \(A_p\) is computed by the two-state digit automaton,
and \(S_p\) by the integer recurrences (7)–(8). Therefore
\(B_L(X)\le Q_L(X)\), without floating-point comparison. One may also take
the minimum of (18) and the earlier threshold-splitting bound; no claim that
one finite bound uniformly improves the other at every height is needed.

For width nineteen, the new exact cube bounds give:

| Height \(X\) | \(Q_{19}(X)/(X-18)\), approximately | Earlier bound, approximately |
|---:|---:|---:|
| \(10^{12}\) | \(1\) | \(1\) |
| \(10^{24}\) | \(0.0252543493552\) | \(0.0422831177969\) |
| \(10^{48}\) | \(1.22133941329\cdot10^{-7}\) | \(3.10113296818\cdot10^{-5}\) |
| \(10^{96}\) | \(2.60678399918\cdot10^{-17}\) | \(4.74816443837\cdot10^{-11}\) |

For example, the new integer bound at \(10^{48}\) is
\[
122133941329012669158223386301334921831775.
\]
These bound possible small-prime failures. They are not counts of governor
runs, successful windows, or new endpoints.

## 7. Exact audit and provenance

The companion joint_carry_valuation.py implements the padded-word recurrence
and the full-cube digit histogram. Its ordinary integer audit checks:

- 50 exact single-shift cube identities against 277,167 Legendre comparisons;
- the 50 corresponding complete carry histograms;
- 317 whole-window instances of (14), including equality when \(L=1\);
- eight direct padded-word coefficient enumerations and the binary
  \(d=4\) padding example.

The result file is JOINT_CARRY_VALUATION_AUDIT.json, SHA256
a323cdb2296a3c392c4f7ffb6d9a2796575b1b3d5788850e2c62138a616d1e02.
The four height certificates use exact integer arithmetic. Printed exponents
and decimal ratios are diagnostics only.

The exact width-nineteen exponent comparisons are independently recorded in
SMALL_PRIME_GROWTH_EXACT_CERTIFICATES.json, SHA256
6a44ff7858084c6782ccbbb4d9cc1b908d2a1019098240ca90c2493cf6a0f8ac.
Those certificates compare algebraic powers by integer recurrences and exact
norm signs; they do not depend on the displayed decimal logarithms.

The universal boundary identity is the same-repository w10 source at commit
c5d8bcb83f815fd6bb5e8e19ae830681c58f075d, source SHA256
19b10e83768b00b391f2f7b4a6ec038dc829bb91abc9cdf25edb7a3ae60f5a1b.
The previously checked full governor-transfer helper supplies payment for
every prime \(p\ge L\); this note therefore uses \(p<L\) throughout (2) and
(17)–(18). The earlier GOVERNOR_TRANSFER.md and its audits remain unchanged.

## 8. Where sharpness is and is not justified

Equation (4) and the positive recurrence give
\[
\#\{1\le n<p^d:V_p(n)<v_p(n)\}=\Theta_p(\lambda_p^d).
\]
Monotonicity between consecutive powers of \(p\) extends this to
\(\Theta_p(X^{\sigma_p})\) at arbitrary heights. Choose a prime \(p<L\)
attaining \(\sigma_L\). Since \(n\) is a factor of \(W_L(n)\), every such
single-prime failure with \(n\ge L\) is included in the unrestricted set
counted by \(B_L(X)\). Removing the finitely many \(n<L\) changes no growth
order. Together with (17), this proves
\[
B_L(X)=\Theta_L(X^{\sigma_L}).
\tag{19}
\]

This lower bound must not be transferred to the intersection with governor
runs. The condition that \(n\) itself is a governor excludes precisely these
single-term failures. We prove an upper bound for the transfer error on
governor runs, and a matching order only for the unrestricted small-prime
failure set. Nor is (19) a lower bound in the actual aligned progression:
the registered R4 small-prime payment can remove these failures there.

The remaining substantive input is still a simultaneous governor-run count,
or another construction controlling all large-prime payments at one endpoint.
This result reduces the quantitative growth requirement and makes the
exception count explicit; it does not supply an unproved correlation theorem.
