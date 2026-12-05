# A character sieve for primitive points on the Bose quartic

Every prime power \(q\ge 1{,}311{,}586\) admits a primitive point on the Bose quartic away from the exceptional polynomial. For the smaller prime powers \(5\le q<1{,}311{,}586\), the same coefficient estimate leaves 4,353 primes and 85 nonprime powers for separate witnesses. All 4,438 occur in the previously enumerated W91 residual inventories. The argument below is an ordinary proof using étale cohomology. The integer replay verifies its numerical bounds. The two-sided all-\(N\) assertion of Erdős 30 remains open.

## Curve and local systems

Put \(M=q^2-1\) and \(T=\operatorname{Res}_{\mathbb F_{q^2}/\mathbb F_q}\mathbb G_m\), so that \(T(\mathbb F_q)\) is cyclic of order \(M\). Let \(C\) be the smooth projective normalization of the torus quartic
\[
F(x,y)=xy(x+y)^2-(xy)^2-xy-(x+y)=0.
\]
Let \(U\subset C\) be the complement of the zeros and poles of \(x,y\), with map \(t:U\to T\). A point \(v\in U(\mathbb F_q)\) has split coordinates \(x,y=x^q\). The prior curve analysis proves geometric irreducibility, geometric connectedness of the Lang quotient over \(U\) of every squarefree degree \(d\mid M\), and that at most 16 geometric places can lie on the additional exceptional equation \(G=(x+y)^3-5xy(x+y)+(xy)^2+xy=0\). The argument counts points of the normalization, so affine singularities need no separate injectivity assumption. [Quartic geometry and exceptional divisor](bose-primitive-quartic.md)

There are exactly five geometric punctures. The smooth origin, \(P=[1:0:0]\) and \(Q=[0:1:0]\) are three. The residual directions at infinity are the roots of \(R^2+R+1\), where \(R=x/y\). In characteristic other than three these are two distinct simple intersections with the line at infinity. Under twisted Frobenius \(R\mapsto R^{-q}\), these two points are both rational if \(q\equiv2\bmod3\) and are exchanged if \(q\equiv1\bmod3\). The points \(P,Q\) are exchanged in every characteristic, and the smooth origin is rational.

In characteristic three write \(u=1/y\). The equation near \((R,u)=(1,0)\) is \((R+1)u^3+Ru^2-R(R-1)^2=0\). The tangent cone \(u^2-(R-1)^2\) has distinct lines. This ordinary node supplies two geometric branches and lowers the geometric genus by at least one from the arithmetic genus three. The slope \(a=(R-1)/u\) has residue \(+1\) or \(-1\). Twisted Frobenius sends \(a\) to \(-a^q\), interchanging the branches. Thus the following bounds apply, where \(b\) counts rational punctures:
\[
r=5,\qquad b=\begin{cases}3&q\equiv2\bmod3,\\1&q\equiv0,1\bmod3,\end{cases}
\qquad
g\le g_*=\begin{cases}2&\operatorname{char}\mathbb F_q=3,\\3&\text{otherwise}.\end{cases}
\]

Choose a coefficient prime \(\ell\nmid qM\) and work over a splitting field in \(\overline{\mathbb Q}_\ell\). A character \(\chi\) of squarefree order \(d>1\) of \(T(\mathbb F_q)\) gives a rank-one summand \(\mathcal L_\chi\) of the pushforward along the degree-\(d\) Lang quotient \(U_d\to U\). Its geometric monodromy is nontrivial because \(U_d\) is geometrically connected and \(\chi\) is faithful on its quotient. The cover is étale over \(U\) and tame at the complement, as \(d\) is prime to the characteristic. Fix an embedding of coefficient algebraic numbers in \(\mathbb C\). Let
\[
S_\chi=\sum_{v\in U(\mathbb F_q)}\chi(t(v)).
\]
Choosing the inverse character to match geometric Frobenius gives the same estimates.

The compact-support trace formula expresses \(S_\chi\) as the alternating trace on \(H_c^\bullet(U_{\overline{\mathbb F}_q},\mathcal L_\chi)\). Degree zero vanishes since \(U\) is connected and nonproper. In degree two, Poincaré duality reduces vanishing to the absence of geometric invariants in the dual. The Grothendieck–Ogg–Shafarevich formula has zero Swan terms, so the Euler characteristic is \(2-2g-r\) and \(\dim H_c^1=2g-2+r=2g+3\). [Compact-support trace formula](https://stacks.math.columbia.edu/tag/03SJ) · [Grothendieck–Ogg–Shafarevich and duality, proof of the Euler characteristic estimate](https://viasm.edu.vn/Cms_Data/Contents/Viasm-EN/Media/file/BaiGiang-12-LN-Vol1.pdf)

The Frobenius eigenvalue bound here also follows from the curve case of the Weil conjectures. Indeed \(H_c^1(U,\mathcal L_\chi)\) is a Frobenius-stable summand of \(H_c^1(U_d,\overline{\mathbb Q}_\ell)\) over the geometric base. The localization sequence for \(U_d\subset C_d\) expresses the latter as an extension of \(H^1(C_d)\) by a quotient of \(H^0(C_d\setminus U_d)\). The former eigenvalues have complex absolute value \(\sqrt q\), while the latter come from permutation of finitely many geometric points. All deck transformations are defined over \(\mathbb F_q\), which ensures Frobenius stability of the character summands. Thus \(|S_\chi|\le(2g+3)\sqrt q\). For the trivial character the exact main term is \(S_1=q+1-b-\operatorname{Tr}(\operatorname{Frob}\mid H^1(C))\), giving \(S_1\ge q+1-b-2g\sqrt q\). [Riemann hypothesis for curves and the cohomological trace formula](https://www2.mathematik.hu-berlin.de/~klingleb/cours/Weil.pdf)

## The normalized coefficients

Let \(e\) be the product of a prefix of \(k\) distinct prime divisors of \(M\), in increasing order. Write \(p_1,\ldots,p_s\) for the remaining primes and put
\[
\theta=\frac{\varphi(e)}e,\quad W=2^k,\quad \delta=1-\sum_{i=1}^s\frac1{p_i}.
\]
An empty prefix has \(e=\theta=W=1\). Use only choices with \(\delta>0\). In a cyclic group, the indicator of membership in the subgroup of \(p\)-th powers is \(p^{-1}\sum_{\psi^p=1}\psi\). Multiplying the complements over primes dividing \(e\) gives the exact \(e\)-free indicator
\[
I_e=\theta\sum_{d\mid e}\frac{\mu(d)}{\varphi(d)}
             \sum_{\operatorname{ord}\chi=d}\chi.
\]
For each group element the primitive indicator is at least
\(I_e(1-\sum_i I_{\text{\(p_i\)-th power}})\). If two tail conditions fail, the expression on the right is allowed to be negative.

After dividing by \(\theta\), the sum of this last expression over \(U(\mathbb F_q)\) is
\[
\sum_{d\mid e}\frac{\mu(d)}{\varphi(d)}
 \sum_{\operatorname{ord}\chi=d}
 \left[\delta S_\chi-\sum_i\frac1{p_i}
       \sum_{\substack{\psi^{p_i}=1\\\psi\ne1}} S_{\chi\psi}\right].
\]
The coefficient of \(S_1\) inside this normalized sum is exactly \(\delta\). Each tail \(\psi\) has order coprime to \(e\). Thus a nontrivial tail character cannot turn a prefix character into the trivial one, and its tail prime and prefix character are determined by their product. The absolute mass of all coefficients, including \(S_1\), is exactly
\[
m=W\left(\delta+\sum_i\frac{p_i-1}{p_i}\right)=W(s-1+2\delta).
\]
The absolute mass of the nontrivial characters is \(m-\delta\). For \(s=0\) this gives \(\delta=1,m=W\). For \(s=1\) it gives \(m=2W\delta\), since the one omitted prime contributes \(1-1/p_1=\delta\). These identities also cover \(k=0\).

If \(N\) counts primitive points in \(U(\mathbb F_q)\) off \(G=0\), it follows that
\[
N\ \ge\ \theta\delta(q+1-b)-
 \theta\bigl[2g_*\delta+(2g_*+3)(m-\delta)\bigr]\sqrt q-16.
\tag{1}
\]
The deduction subtracts the at most 16 exceptional places after lower-bounding the number of primitive points. When \(q\ge5\), \(|S_1-q|\le 2g_*\sqrt q+2\le9\sqrt q\). A coarser uniform version is
\[
N\ge\theta\delta q-9\theta m\sqrt q-16.\tag{2}
\]

## Exact integer test and global cutoff

Write \(\theta=t/e\), with \(t=\prod_{p\mid e}(p-1)\). Take \(D=\prod_i p_i\), \(v=D-\sum_i D/p_i>0\), so \(\delta=v/D\). Define the integers
\[
L=t v(q+1-b)-16eD,\quad
R=t\left[(2g_*+3)W\bigl((s-1)D+2v\bigr)-3v\right].
\]
Here \(R\ge0\). The right side of (1) is strictly positive exactly when \(L>0\) and \(L^2>qR^2\). Neither square-root rounding nor a weak inequality is used. The two inequalities certify positivity of this lower bound. A failed test leaves the existence question for that \(q\) to a witness.

For a simple global bound from (2), put
\[
T=9W\left(\frac{s-1}{\delta}+2\right)+2.
\]
We have \(\theta W=\prod_{p\mid e}2(1-1/p)\ge1\). Also \(s-1+2\delta\ge1\) for \(s=0\), for \(s=1\) since \(\delta\ge1/2\), and for \(s\ge2\) since \(\delta>0\). Thus \(\theta m\ge1\). If \(\sqrt q\ge T\), then \(\theta\delta\sqrt q(\sqrt q-9m/\delta)\ge 18\theta m+4\theta\delta>16\).

For each \(w=\omega(M)\le12\), first take \(k=\min(2,w)\). Using the first \(w\) rational primes gives lower bounds on \(\theta,\delta\) for all increasing lists of that length. In (1) divided by \(\theta\delta\), the coefficient of \(\sqrt q\) is \((2g_*+3)W((s-1)/\delta+2)-3\). It decreases as \(\delta\) increases when \(s\ge1\); when \(s=0\), \(\delta=1\). The exceptional term \(16/(\theta\delta)\) also decreases. For a uniform table, use \(g_*=3,\ b=3\). For fixed parameters the sign is that of an upward quadratic in \(\sqrt q\) with one positive root. Consequently the first positive integer in the table certifies all larger integers.

| \(w\) | \(\lceil T\rceil^2\) | First integer \(q\) with strict (1) |
|---:|---:|---:|
| 1 | 400 | 290 |
| 2 | 1,444 | 1,187 |
| 3 | 5,476 | 4,885 |
| 4 | 16,641 | 15,472 |
| 5 | 40,804 | 38,651 |
| 6 | 87,025 | 84,137 |
| 7 | 167,281 | 163,044 |
| 8 | 303,601 | 297,690 |
| 9 | 518,400 | 511,483 |
| 10 | 837,225 | 827,143 |
| 11 | 1,324,801 | 1,311,586 |
| 12 | 2,019,241 | 2,004,271 |

For \(w=12\), \(q>\sqrt{37\#}\) because \(q^2-1\ge37\#=7{,}420{,}738{,}134{,}810\). This exceeds \(2{,}019{,}241\). For \(w\ge12\) use \(s=10,\ k=w-10\) in the first-primes comparison. Passing to \(w+1\) shifts every tail prime upwards, so \(\delta\) does not decrease and \(W\) doubles. Hence \(\lceil T_{w+1}\rceil^2\le4\lceil T_w\rceil^2\). The square root of the primorial grows by a factor of at least \(\sqrt{41}>4\). Induction gives the required bound for every \(w\ge12\). The largest finite-table bound for \(w\le11\) is \(1{,}311{,}586\).

## Native replay and coverage

The Python program sieves smallest prime factors up to the cutoff. It visits every \(p^a\) for primes \(p\) and positive \(a\) in the tested interval once. It factors \(q-1,q+1\) separately and tests every prefix choice, including the empty prefix. With the W91 residual inventories in the same directory, run the following command. [Replay program](character_sieve.py)

~~~~sh
python3 -B character_sieve.py --legacy-primes quartic-residual-primes.txt --legacy-extensions quartic-residual-extensions.json --emit character-residuals.txt
~~~~

The run tested 100,849 primes and 261 nonprime powers. On this same range the coarser (2) leaves 4,472 primes and 89 nonprime powers. The signed estimate (1) leaves 4,353 primes and 85 nonprime powers. The largest residuals are \(614{,}041\) and \(214{,}369\), respectively. The sorted refined residual rows use one ASCII line per \(q,a\), in the form `q a` followed by LF. Their SHA-256 is `4847ee0b8cef96419601cf4a94abec3484955389de3070900813daabcdd4bda7`. All 4,438 rows match the earlier 49,365-prime and 238-extension inventories. [Native replay output](character-sieve-replay.json) · [Prior prime inventory](quartic-residual-primes.txt) · [Prior extension inventory](quartic-residual-extensions.json)

A matching inventory entry links a residual to the earlier witness verification. In particular \(q=7,8,9\) use unrestricted Bose witnesses in that earlier work. The all-\(q\) integer Sidon bound follows using those separately verified constructions where the quartic test is inconclusive. This calculation starts at \(q=5\). The separate four-mark obstruction applies at \(q=4\). [Earlier coverage and exclusions](bose-quartic-effective-sieve.md)
