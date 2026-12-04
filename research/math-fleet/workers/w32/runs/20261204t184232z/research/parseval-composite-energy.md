# Prime Parseval bound and a composite-modulus energy refinement

Status: ordinary mathematical proof for research review; not checked by Lean.
No claim of novelty or of a solution to Erdős 661.
Worker research/math-fleet/w32, run 20261204t184232z.
Prepared by /root/pr_audit, 2026-12-04.
Persistence authorization: Git blob only, with no tree or reference mutation.

## 1. Setup and conclusions

Let \(M\ge1\), \(V_M=(\mathbb Z/M\mathbb Z)^2\), and
\[
 Q(x,y)=xy,\qquad
 D=\{Q(a-b):a\in A,\ b\in B\},\qquad
 a=|A|,\ b=|B|,\ T=ab,\ k=|D|.
\]
When \(T=0\), every product-cardinality claim below is immediate. Assume \(T>0\) unless stated otherwise, so \(1\le k\le M\).

For a prime \(p\) and \(k<p\), the exact conclusion is
\[
 \boxed{(p-k)T\le p^2k(p-1).}
\tag{1}
\]
It follows independently that \(T\le p^2k^2\).

The comparison with the previously derived cardinality-sum bound
\(a+b\le p(k+1)\) is exact: for \(k>1\), the Parseval product bound is better precisely when
\[
 p(k-1)\ge k(k+3).
\tag{2}
\]
For primes \(p\ge11\), it is strictly better for \(2\le k\le p-5\), and worse for \(p-4\le k\le p-1\).

For arbitrary positive \(M\), define the quotient fiber energies \(E_q(A),E_q(B)\) in Section 5. Then
\[
 \boxed{(M-k)T^2
 \le k\sum_{\substack{q\mid M\\q>1}}\varphi(q)q^2E_q(A)E_q(B).}
\tag{3}
\]
A weaker bound depending only on \(M,a,b,k\) is
\[
 \boxed{(M-k)T\le M^2k\,G(M),\qquad
 G(M)=\sum_{t=1}^{M-1}\gcd(t,M)^2.}
\tag{4}
\]
Consequently,
\[
 G(M)\le k(M-k)\quad\Longrightarrow\quad T\le M^2k^2.
\tag{5}
\]
This covers additional intermediate palette sizes for some composite moduli, but does not settle all composite masks.

## 2. Character-matrix normalization and Parseval

Put \(e_M(z)=\exp(2\pi i z/M)\), interpreted on residues. For a unit \(t\bmod M\), consider the matrix
\[
 K_t(x,y)=e_M(tQ(x-y)),\qquad x,y\in V_M.
\]
The identity
\[
 Q(x-y)=x_1x_2+y_1y_2-x_1y_2-x_2y_1
\]
writes \(K_t\) as two diagonal matrices of unit-modulus phases around the unnormalized Fourier matrix for the pairing \(x_1y_2+x_2y_1\).

The pairing is nondegenerate because \(t\) is a unit. Character orthogonality gives
\[
 K_tK_t^*=M^2I,\qquad \|K_t\|_{\ell^2\to\ell^2}=M.
\tag{6}
\]
All norms here use counting measure. Thus for indicators of \(A,B\),
\[
 \left|\sum_{x\in A,y\in B}e_M(tQ(x-y))\right|
 \le M\sqrt{T}.
\tag{7}
\]
The same matrix bound holds for arbitrary complex-valued input weights, with the right side \(M\|f\|_2\|g\|_2\).

Now take \(M=p\) prime. Define the nonnegative integer multiplicities
\[
 c_d=|\{(x,y)\in A\times B:Q(x-y)=d\}|
\]
and their unnormalized additive Fourier transform
\[
 S_t=\sum_d c_d e_p(td).
\]
Then \(\sum_d c_d=T\), \(S_0=T\), and one-dimensional Parseval says
\[
 p\sum_d c_d^2=\sum_t|S_t|^2.
\tag{8}
\]
Every \(t\ne0\) is a unit, so (7) gives
\[
 p\sum_d c_d^2\le T^2+(p-1)p^2T.
\tag{9}
\]
On the other hand, exactly \(k\) of the \(c_d\)'s are nonzero, so Cauchy-Schwarz gives
\[
 T^2\le k\sum_d c_d^2.
\tag{10}
\]
Combining (9) and (10), then dividing by \(T>0\), proves (1). Equivalently,
\[
 k\ge\frac{pT}{T+p^2(p-1)}.
\tag{11}
\]

No odd-characteristic hypothesis is needed for \(Q(x,y)=xy\); the unit-character matrix calculation also works for \(p=2\). Transferring to a sum-of-two-squares palette is a separate coordinate-change question.

## 3. Independent recovery of the product bound

For \(1\le k\le p-1\),
\[
 k(p-k)-(p-1)=(k-1)(p-k-1)\ge0.
\]
Therefore
\[
 T\le\frac{p^2k(p-1)}{p-k}\le p^2k^2.
\tag{12}
\]
This proof does not use Cauchy-Davenport or the earlier cardinality-sum argument.

If \(k=p\), the same target follows from \(a,b\le p^2\). If \(k=0\), then \(T=0\). Thus the product bound is recovered for all palettes over the prime field.

This does not establish the more informative sum bound \(a+b\le p(k+1)\). The two methods control different aspects of the pair of cardinalities.

## 4. Exact comparison with the sum-bound consequence

The earlier sum theorem and AM-GM give
\[
 T\le B_{\rm sum}(p,k):=\frac{p^2(k+1)^2}{4}.
\]
The Parseval argument gives
\[
 T\le B_{\rm F}(p,k):=\frac{p^2k(p-1)}{p-k}
 \qquad(1\le k<p).
\]
These are real numerical bounds; integer ceilings/floors may strengthen either slightly.

Since \(p-k>0\), comparison reduces to
\[
 4k(p-1)\le(p-k)(k+1)^2.
\]
The difference of right and left sides factors as
\[
 (p-k)(k+1)^2-4k(p-1)
 =(k-1)\bigl(p(k-1)-k(k+3)\bigr).
\tag{13}
\]
Consequently:

- At \(k=1\), both bounds are exactly \(p^2\).
- For \(k>1\), Fourier is at least as strong exactly when
  \[
    p\ge k+4+\frac4{k-1}.
  \]
- For primes \(p\in\{2,3,5,7\}\), Fourier is strictly weaker at every permissible \(k\ge2\).
- For primes \(p\ge11\), Fourier is strictly stronger for \(2\le k\le p-5\), and strictly weaker for \(p-4\le k\le p-1\).

There are no additional equality cases for prime \(p\). Equality in (13) with \(k>1\) would require \(k-1\mid4\), giving \((k,p)=(2,10),(3,9),(5,10)\), none prime.

For a fixed \(0<\alpha<1\) and \(k\sim\alpha p\), the Fourier bound has order \(p^3\), whereas the sum-bound product consequence has order \(p^4\). This is a substantial numerical improvement in that regime, but it is a standard finite-field second-moment phenomenon, not evidence of a new real-plane construction.

## 5. The weighted composite analogue

For every divisor \(q\mid M\), let
\[
 \pi_q:V_M\longrightarrow V_q
\]
be coordinatewise reduction, and define
\[
 \alpha_q(x)=|A\cap\pi_q^{-1}(x)|,\qquad
 \beta_q(y)=|B\cap\pi_q^{-1}(y)|.
\]
Their collision energies are
\[
 E_q(A)=\sum_{x\in V_q}\alpha_q(x)^2,\qquad
 E_q(B)=\sum_{y\in V_q}\beta_q(y)^2.
\tag{14}
\]
Equivalently, \(E_q(A)\) counts ordered pairs of points of \(A\) congruent modulo \(q\).

Every nonzero frequency \(t\bmod M\) has a unique conductor
\[
 q=M/\gcd(t,M)>1,
\]
and can be written \(t=(M/q)\tau\), with \(\tau\) a unit modulo \(q\). There are \(\varphi(q)\) such frequencies for each \(q\).

The character sum descends exactly:
\[
 S_t
 =\sum_{x,y\in V_q}\alpha_q(x)\beta_q(y)
             e_q(\tau Q(x-y)).
\]
Applying the weighted version of (6) in modulus \(q\) gives
\[
 |S_t|^2\le q^2E_q(A)E_q(B).
\tag{15}
\]
Parseval in modulus \(M\), followed by support Cauchy-Schwarz, now gives
\[
 \frac{MT^2}{k}\le T^2+
 \sum_{\substack{q\mid M\\q>1}}\varphi(q)q^2E_q(A)E_q(B),
\]
which is exactly (3).

This retains information about quotient-fiber concentrations. It does not replace a palette by the Cartesian product of its prime-factor projections, so it is applicable to correlated CRT masks as well.

However, it does not by itself turn the cardinality of a correlated mask into a bound on all those fiber energies. Nor can the energies generally be replaced by the cardinalities of the projected sets.

## 6. A usable uniform criterion for composite moduli

Put \(g=M/q\). A point fiber of \(\pi_q\) has exactly \(g^2\) elements. Hence
\[
 E_q(A)\le g^2a,\qquad E_q(B)\le g^2b.
\]
Substitution into (3) gives (4), because
\[
 G(M)=
 \sum_{\substack{q\mid M\\q>1}}
   \varphi(q)(M/q)^2
 =\sum_{t=1}^{M-1}\gcd(t,M)^2.
\tag{16}
\]
For \(0<k<M\), condition (5) then follows by division by \(M-k\).

For a prime power \(M=p^e\),
\[
 G(p^e)
 =\sum_{j=0}^{e-1}(p-1)p^{e-j-1}p^{2j}
 =p^{e-1}(p^e-1)
 =\frac{M(M-1)}p.
\tag{17}
\]
For general \(M\), one convenient multiplicative form is
\[
 G(M)+M^2=M^2\sum_{q\mid M}\frac{\varphi(q)}{q^2}.
\tag{18}
\]

Examples of newly covered intermediate sizes, restricting to \(k\ge3\) and \(2k<M\), are:

| Modulus \(M\) | \(G(M)\) | Sizes satisfying (5) below \(M/2\) |
|---|---:|---|
| 8 | 28 | none |
| 9 | 24 | none |
| 25 | 120 | \(7\le k\le12\) |
| 49 | 336 | \(9\le k\le24\) |
| 77 | 1276 | \(25\le k\le38\) |

These are consequences of the proved inequality and elementary integer arithmetic, not exhaustive searches over point sets.

The more precise energy estimate can sometimes do better. Define, for \(T>0\),
\[
 W_M(A,B)=\frac{1}{M^2T}
 \sum_{\substack{q\mid M\\q>1}}
 \varphi(q)q^2E_q(A)E_q(B).
\]
Then \(W_M(A,B)\le G(M)\), and (3) becomes
\[
 (M-k)T\le M^2kW_M(A,B).
\tag{19}
\]
Any additional structural argument proving \(W_M(A,B)\le k(M-k)\) would establish the desired product bound for that configuration. This is a sufficient condition, not a property proved here for all masks.

## 7. A sharp-target example where the energy method still loses

Take \(M=9\) and
\[
 A=B=H=\{(x,y)\in(\mathbb Z/9\mathbb Z)^2:3\mid x\}.
\]
Then
\[
 a=b=27,\qquad T=729,\qquad D=\{0,3,6\},\qquad k=3.
\]
The target is attained exactly:
\[
 T=729=M^2k^2.
\tag{20}
\]

Modulo 3, there are three nonempty point fibers, each containing nine points; modulo 9, each occupied fiber is a singleton. Thus
\[
 E_3(A)=E_3(B)=243,\qquad E_9(A)=E_9(B)=27.
\]
These saturate the fiber bounds used in Section 6, so \(W_9(A,B)=G(9)=24\).

The distance multiplicities are
\[
 (c_0,c_1,\ldots,c_8)=(405,0,0,162,0,0,162,0,0).
\tag{21}
\]
Indeed, differences of two points of the subgroup \(H\) are uniformly distributed on \(H\), with 27 representations each. Among the 27 possible differences, 15 have product zero and six each have products 3 and 6.

The Fourier magnitudes are
\[
 |S_t|=
 \begin{cases}
  729,&t=3,6,\\
  243,&t\in(\mathbb Z/9\mathbb Z)^\times.
 \end{cases}
\]
Thus every operator-norm estimate (15) is also attained exactly.

The remaining loss is support Cauchy-Schwarz:
\[
 \sum_d c_d^2=216513
 \quad\text{but}\quad
 T^2/k=177147.
\tag{22}
\]
The normalized bound (19) only yields \(T\le972\), while the desired cap is 729.

This example pinpoints a limitation: better estimates for the quotient-fiber energies or the individual character sums alone cannot sharpen these particular steps, because both are already equalities. To obtain the target uniformly through this route, one must exploit more information about the distribution of multiplicities on the palette, or use a different coupled argument. The example does not disprove the full composite product inequality.

The displayed counts and the table in Section 6 were also checked by exact finite JavaScript arithmetic. Those checks are diagnostic; the derivations above justify the statements.

## 8. Primary literature context and status

A directly relevant primary antecedent is Igor E. Shparlinski, “On the set of distances between two sets over finite fields,” International Journal of Mathematics and Mathematical Sciences (2006), Article 59482:
https://doi.org/10.1155/IJMMS/2006/59482
Author-institution record:
https://researchers.mq.edu.au/en/publications/on-the-set-of-distances-between-two-sets-over-finite-fields/

Theorem 2.1 and its proof, equations (2.4), (2.6)–(2.9), use the same character-sum, Parseval, and support-Cauchy mechanism for the usual finite-field squared distance. The published denominator is \(q^{d+1}+|A||B|\). Keeping the exact number \(p-1\) of nonzero characters gives the constant retained here; the hyperbolic-form normalization is proved directly in Section 2. No novelty is claimed.

For additional primary context, Doowon Koh and Hae-Sang Sun, “Distance sets of two subsets of vector spaces over finite fields,” arXiv:1212.5305v2, reviews that theorem as equation (1.1) and develops further bounds:
https://arxiv.org/abs/1212.5305v2

None of the Fourier or composite-energy statements in this note has a Lean checker receipt. They are research lemmas and diagnostic obstructions, not a formal completion of the upstream real-plane problem.
