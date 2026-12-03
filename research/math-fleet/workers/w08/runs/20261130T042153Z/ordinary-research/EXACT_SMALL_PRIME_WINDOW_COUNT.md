# Exact fixed-prime window failure counts with incoming carries

This addendum sharpens the finite-height certificates in
JOINT_CARRY_VALUATION_BOUND.md without changing that frozen theorem or its
asymptotic exponent. For each fixed prime, the new count is exact at the
requested height. The final sum over different primes remains a union bound.
No governor-run count, successful endpoint, or Lean verdict is inferred.

## 1. The exact quantity being counted

For a prime \(p\), fixed width \(L\ge1\), and integer \(X\ge L\), define
\[
F_{p,L}(X)=
\#\{L\le n\le X:\ V_p(n)<v_p(W_L(n))\},
\]
where
\[
V_p(n)=v_p\binom{2n}{n},\qquad
W_L(n)=\prod_{j=0}^{L-1}(n-j).
\]
Set
\[
e_0=\min\{e\ge1:p^e>L-1\},\qquad P=p^{e_0}.
\]
Thus \(P\ge L\). The residue of \(n\) modulo \(P\) separates the endpoints
into two disjoint classes:

1. Residue \(r\ge L\): every window valuation is less than \(e_0\).
2. Residue \(j<L\): the term \(n-j\) is the unique window term divisible by
   \(P\), and its exact valuation is an integer \(e\ge e_0\).

Uniqueness follows because distinct offsets differ by less than \(P\).
Because \(n\ge L\), the term in the second case is positive.

## 2. A carry statistic that accounts for the boundary exactly

For \(b\in\{0,1\}\), let \(K_{p,b}(q)\) be the number of outgoing carries
when adding \(q+q\) in base \(p\), with an incoming carry \(b\) into the
lowest digit. The incoming carry itself is not counted again; only carries
out of the quotient digits are counted.

For every \(q\ge0\),
\[
K_{p,b}(q)=V_p(q)+b\,v_p(2q+1).
\tag{1}
\]
To see this directly, the carry into digit position \(a\ge1\) is
\[
\left\lfloor\frac{2q+b}{p^a}\right\rfloor
-2\left\lfloor\frac q{p^a}\right\rfloor.
\]
It is either zero or one. When \(b\) changes from zero to one, this
quantity increases exactly when \(p^a\mid2q+1\). Summing over \(a\)
proves (1). The sum is finite. For \(p=2\), the correction is always zero
because \(2q+1\) is odd; both initial carry states still have the correct
interpretation.

If \(0\le r<p^e\), put \(b=\lfloor2r/p^e\rfloor\in\{0,1\}\). The checked
boundary identity now reads
\[
V_p(p^e q+r)=V_p(r)+K_{p,b}(q).
\tag{2}
\]
This retains the entire boundary correction. In particular, it does not
replace (2) by the weaker inequality that discards it. The identity also
handles \(q=0\): no quotient digit emits an outgoing carry, so
\(K_{p,b}(0)=0\).

For an integer upper bound \(Q\), integer threshold \(T\), and a flag
\(u\in\{0,1\}\), define
\[
H_{p,b}^{\,u}(Q,T)=
\#\{0\le q\le Q:\ K_{p,b}(q)<T,\
                  [u=0\ \text{or}\ p\nmid q]\}.
\]
Set this count to zero when \(Q<0\) or \(T\le0\). The flag \(u=1\)
restricts to unit quotients and therefore excludes zero.

Each \(H\) is computed by a bounded base-\(p\) digit histogram with initial
carry \(b\). At each digit \(a\) and incoming state \(c\), the outgoing
state is exactly \(\mathbf1_{2a+c\ge p}\). A tight state enforces \(q\le Q\);
the unit flag excludes a zero lowest digit. Each integer has one consistent
carry path, so this is an exact integer count.

## 3. Endpoints with every valuation below the cutoff

If \(n\bmod P=r\ge L\), write \(n=Pq+r\). For every \(j<L\),
\[
0<r-j<P,\qquad
v_p(n-j)=v_p(r-j).
\]
The equality follows because \(Pq\) is divisible by \(p^{e_0}\),
whereas the positive remainder \(r-j<P\) has valuation less than \(e_0\).
Consequently the entire window cost is fixed by the residue:
\[
\omega_r=v_p(W_L(r))
        =v_p(r!)-v_p((r-L)!).
\]
Put
\[
b_r=\left\lfloor\frac{2r}{P}\right\rfloor,\qquad
Q_r=\left\lfloor\frac{X-r}{P}\right\rfloor.
\]
Equation (2) shows that the number of failures in this residue is exactly
\[
H_{p,b_r}^{\,0}\bigl(Q_r,\ \omega_r-V_p(r)\bigr).
\]
All quotients \(q\ge0\) are allowed here, including \(q=0\), since
\(r\ge L\) already guarantees the endpoint lower bound. Thus the exact
contribution of this class is
\[
F^{\rm low}_{p,L}(X)=
\sum_{r=L}^{P-1}
H_{p,b_r}^{\,0}
\left(\left\lfloor\frac{X-r}{P}\right\rfloor,\ 
      v_p(r!)-v_p((r-L)!)-V_p(r)\right).
\tag{3}
\]
If \(P=L\), the sum is empty, as it should be.

## 4. Endpoints with a unique high-valuation term

Otherwise \(n\bmod P=j<L\). Let \(e=v_p(n-j)\ge e_0\), and write
\[
n=p^e q+j,\qquad p\nmid q,\quad q\ge1.
\]
For \(i\ne j\), the nonzero integer \(j-i\) has absolute value less than
\(P\le p^e\), hence has valuation strictly below \(e\). Therefore
\[
v_p(n-i)=v_p(|j-i|).
\]
The window cost is now exact:
\[
v_p(W_L(n))=e+\kappa_j,\qquad
\kappa_j=v_p(j!)+v_p((L-1-j)!).
\tag{4}
\]
This uses the valuation of the actual maximizing term, rather than assigning
an independent high-valuation cost to every window factor.

Put
\[
b_{e,j}=\left\lfloor\frac{2j}{p^e}\right\rfloor,\qquad
Q_{e,j}=\left\lfloor\frac{X-j}{p^e}\right\rfloor.
\]
By (2) and (4), the number of failures at this exact pair \((e,j)\) is
\[
H_{p,b_{e,j}}^{\,1}
\bigl(Q_{e,j},\ e+\kappa_j-V_p(j)\bigr).
\]
Different pairs \((e,j)\) describe disjoint sets of endpoints: \(j\) is
the unique residue in the window, and the unit condition makes \(e\) the
exact valuation. Every such endpoint is at least \(p^{e_0}\ge L\).
The exact high-valuation contribution is consequently
\[
F^{\rm high}_{p,L}(X)=
\sum_{\substack{e\ge e_0\\p^e\le X}}\ 
\sum_{j=0}^{L-1}
H_{p,b_{e,j}}^{\,1}
\left(\left\lfloor\frac{X-j}{p^e}\right\rfloor,\
e+v_p(j!)+v_p((L-1-j)!)-V_p(j)\right).
\tag{5}
\]
The possible incoming carry one occurs only near the cutoff, but it is
retained even there. No condition \(2j<p^e\) is silently imposed.

The residue partition is exhaustive and disjoint. Combining (3) and (5)
therefore gives the exact identity
\[
\boxed{\quad
F_{p,L}(X)=F^{\rm low}_{p,L}(X)+F^{\rm high}_{p,L}(X).
\quad}
\tag{6}
\]

## 5. The finite governor-transfer bound

For the governor-run transfer, only primes \(p<L\) remain, since the checked
inheritance theorem pays every prime \(p\ge L\). Define
\[
U_L(X)=\min\left(X-L+1,\
                 \sum_{\substack{p<L\\p\ {\rm prime}}}F_{p,L}(X)\right).
\tag{7}
\]
Each summand is exact; (7) is a union bound because an endpoint may fail
at several primes. If \(G_L(X)\) counts length-\(L\) governor-run endpoints,
then
\[
\#\{L\le n\le X:W_L(n)\mid C(n)\}
\ge G_L(X)-U_L(X).
\tag{8}
\]
The exact local counts are bounded by the earlier cube bounds, so
\(U_L(X)\le Q_L(X)\) from the frozen companion note. Its proved asymptotic
exponent remains valid, with no new correlation assumption.

For width nineteen the exact integer calculation gives:

| Height \(X\) | Earlier threshold bound / \((X-18)\) | Joint cube bound / \((X-18)\) | Exact-local union bound \(U_{19}(X)/(X-18)\) |
|---:|---:|---:|---:|
| \(10^{12}\) | \(1\) | \(1\) | \(0.778064909255\) |
| \(10^{24}\) | \(0.0422831177969\) | \(0.0252543493552\) | \(0.00268974202025\) |
| \(10^{48}\) | \(3.10113296818\cdot10^{-5}\) | \(1.22133941329\cdot10^{-7}\) | \(1.18417054744\cdot10^{-8}\) |
| \(10^{96}\) | \(4.74816443837\cdot10^{-11}\) | \(2.60678399918\cdot10^{-17}\) | \(1.16286766394\cdot10^{-18}\) |

At \(X=10^{48}\), the new exact-local union bound is the integer
\[
11841705474448313555548545545342515171661.
\]
At \(X=10^{96}\), it is
\[
1162867663941457964289229806526330656548043347314142378189756394494958040857577.
\]
The displayed ratios are only decimal diagnostics; the counts and comparisons
are computed as integers.

## 6. Validation and limits

The separate script exact_small_prime_window_counts.py implements (3)–(7).
It retains both incoming carry states and the unit-quotient restriction.
Meaningful finite checks, without another large endpoint search, comprise:

- 320 bounded-histogram cases for both incoming states and both unit flags;
- 15,082 comparisons of direct digit carries with
  \(V_p(q)+b\,v_p(2q+1)\);
- 448 exact fixed-prime window counts, checked against 311,648 direct
  Legendre whole-window comparisons.

These tests include \(q=0\), \(Q=0\), nonpositive thresholds, \(L=1\),
\(P=L\), the smallest and largest window offsets, and boundary carry one.
The four large-height computations use digit histograms and fixed residue
classes, not enumeration of the endpoint interval or expansion of binomial
coefficients.

The complete integer output is EXACT_SMALL_PRIME_WINDOW_COUNTS.json,
SHA256 07a75f4f246a421803f0e23d78f48cdc12260934d73af06bee4a9dbf584a4d87.
The frozen companion JOINT_CARRY_VALUATION_BOUND.md has SHA256
030e3e1fe91b521e6de77f264c6e7125b6d0b0823e3951893051f1ace570b95b.
Its source, script, audit, and prior review remain unchanged.

The exact accounting here is for small-prime failure at arbitrary endpoints.
It does not count failures after conditioning on all governor premises, and
does not produce a lower bound for governor runs. A governor-run count
exceeding (7) would force a full-window witness through (8); establishing
such simultaneous runs remains an unsupplied mathematical input.
