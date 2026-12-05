# An effective decision procedure for every rational polynomial index family

Let $T(n)=n(n+1)/2$ and let $D$ be the decimal adjacent-digit absolute-difference transform. For any fixed $P\in\mathbb Q[X]$ define
$$E(P)=\{k\ge0:\ P(10^k)\in\mathbb N,\ D(T(P(10^k)))\text{ is triangular}\}.$$

**Theorem.** An algorithm taking the coefficients of $P$ computes a finite set of exponents and finitely many arithmetic progressions with explicit starting points whose union is exactly $E(P)$. In particular, it decides emptiness and finiteness and computes every exceptional hit. The numerical bounds can be very large. For constant $P$, the answer follows from a single integrality, sign, and triangle test. An infinite set of exponents for a constant index produces a single triangular input.

The decimal stabilization in [RIGIDITY.md](RIGIDITY.md) gives exact rational output polynomials on eventual congruence classes. The remaining finite-exception bound follows here from an effective hyperelliptic theorem after cubing the argument. This supplies a cutoff for the part previously treated with Siegel's finiteness theorem.

## An effective start for every stabilized class

Set $Q=P(P+1)/2$. First decide integrality of $P(10^k)$ by iterating $10^k$ modulo a common coefficient denominator. The first repeated state determines a preperiod and a period. Decide its eventual sign by the leading coefficient: for a nonconstant polynomial $F=\sum f_i X^i$ of degree $d$, the leading term dominates once $X>1+\sum_{i<d}|f_i|/|f_d|$. Test every discarded initial exponent directly. A negative eventual index removes its tail. Refine the remaining classes by $10^k$ modulo a common positive coefficient denominator $c$ of $Q$.

The following choices make the decimal threshold explicit and algorithmic. Write $Q(X)=\sum_{i=0}^d q_i X^i$ and set $X=10^k$. For $0\le j\le d$ compute
$$A_j=\lfloor Q(X)/X^j\rfloor,\qquad
S_j(X)=\sum_{i\ge j}q_i X^{i-j},\qquad E_j(X)=\sum_{i<j}q_i X^{i-j}.$$
For $X>c\sum_{i<j}|q_i|$ and $X\ge1$, one has $|E_j|<1/c$ whenever the sum is nonzero. If $i_0<j$ is the greatest index with $q_{i_0}\ne0$, impose also $X>1+\sum_{i<i_0}|q_i|/|q_{i_0}|$ to fix the sign of $E_j$. A zero tail needs no condition. The fractional part of $S_j(X)$ is constant on the chosen class. Thus $A_j=S_j(X)+c_j$ for an explicitly computed rational $c_j$, including the downward correction when $S_j$ is integral and $E_j<0$. Impose $X>1+\sum_i|q_i|$ to ensure $A_{d+1}=0$ on positive classes. The least exponent exceeding the maximum of these rational bounds can be found by successive multiplication by ten.

The base-$X$ blocks $A_j-XA_{j+1}$ are consequently $\alpha X+\beta$ with rational constants and $0\le\alpha\le1$. For $0<\alpha<1$ refine the classes so that the fractional part of $\alpha10^k$ is constant. This is another finite residue iteration. The block equals $\lfloor\alpha10^k\rfloor+c'$ for a fixed integer $c'$. Long division gives a preperiod of length $a$ and period $v$ of the canonical expansion of $\alpha$. Choose an integer $r\ge1$ with $10^r>|c'|$. In the nonterminating case, once $k\ge a+r+v$, a carry or borrow from the last $r$ digits can cross at most $v$ further digits. The periodic part contains both a digit different from zero and a digit different from nine. Restriction modulo $v$ fixes the edited suffix. For a terminating expansion with $a$ digits, $k\ge a+r$ separates the fixed suffix from the nonzero prefix. A negative edit borrows from the last nonzero prefix digit and fills the intervening places with nines.

When $\alpha=0$, the block is a fixed nonnegative integer padded by zeros. When $\alpha=1$, it is $10^k-b$ with fixed integer $b\ge1$ and equals a run of nines followed by a fixed suffix. Choose $r$ with $10^r$ larger than the fixed integer being padded or subtracted. Remove identically zero leading blocks and omit leading padding exactly as in the decimal stabilization lemma. For an interior $\alpha>0$, long division also gives the place of its first nonzero digit. Include this finite place in the fixed prefix. For a terminating block whose first nonzero digit disappears through borrowing, the resulting fixed prefix and its following run of nines give the new first nonzero place directly.

Take a common multiple $t$ of all block periods and all progression periods. On each refined class the emitted word consists of fixed pieces and runs of fixed length-$t$ blocks. Their repeat counts have the form $(k-s_j)/t$ with explicit integers $s_j$ obtained by aligning the fixed prefix and suffix to the class. Increase the start until $k\ge s_j+2t$ for every such run. A concrete start $K$ is the first exponent on the class past the residue preperiods, all floor, sign, leading-digit and suffix bounds above, and these repetition bounds. With two copies available, the boundary differences stabilize. Summing the fixed digit words and repeated geometric series gives $H\in\mathbb Q[X]$ with
$$D(T(P(10^k)))=H(10^k)\qquad(k\ge K\text{ on this class}).$$
Each threshold arose from an explicit comparison of integers or rationals. No limit-detection heuristic is needed.

## The squarefree factor and its constant term

On one such infinite class put $R=8H+1$. For every $k\ge K$ in the class, $R(10^k)$ is a positive integer congruent to 1 modulo 8. A value is a rational square exactly when it is an integer square, and an odd square $y^2$ gives the triangular index $(|y|-1)/2$.

The rational $H(0)$ is integral at 2. In fact, for a common denominator $c_0>0$ write $c_0H(X)=h_0+XG(X)$ with $G\in\mathbb Z[X]$. Taking an exponent on the class at least $v_2(c_0)$ shows $2^{v_2(c_0)}\mid h_0$ from integrality of $H(10^k)$. Thus $R(0)=1+8H(0)$ is a 2-adic unit. In particular $R$ is nonzero and no root at zero can interfere with the cubic substitution below.

Factor $R=B^2S$ in $\mathbb Q[X]$, keeping the rational scalar in the squarefree polynomial $S$. This uses rational factorization or squarefree decomposition. If $S$ is constant, its sign and square status are decidable by testing numerator and denominator in lowest terms. A positive rational square admits the whole stabilized class. A non-square constant admits no $k$ with $B(10^k)\ne0$. The zero scalar cannot occur. In every case the finitely many rational roots of $B$ can be obtained from rational factorization and checked directly for membership in $\{10^k:k\ge0\}$. On a valid stabilized class $B(10^k)=0$ would give $R(10^k)=0$, impossible by positivity. The same observation handles rational roots of $S$ itself. In particular constant negative scalars and zeros introduce no untested exceptions.

## An integer bound for all finite exceptional hits

Suppose $S$ is nonconstant. Its roots are simple, and $S(0)\ne0$. Choose a positive common denominator $c_1$ of its coefficients so $c_1^2S\in\mathbb Z[X]$. If $R(10^k)=y^2$ and $B(10^k)\ne0$, the rational number $z=c_1 y/B(10^k)$ has integer square $c_1^2S(10^k)$. A rational number whose square is integral is an integer.

Write $k=3j+r$ with $0\le r\le2$, put $u=10^j$ and form
$$f_r(U)=c_1^2 S(10^r U^3)\in\mathbb Z[U],\qquad f_r(u)=z^2.$$
Its degree is $m=3\deg S\ge3$. Each root of $f_r$ is nonzero, and
$$f_r'(U)=3c_1^2 10^r U^2 S'(10^r U^3)$$
is nonzero at each such root. Hence $f_r$ has no repeated roots. This argument also covers linear and quadratic $S$.

Apply Theorem 2.2 and equation (2.6) of Bérczes, Evertse and Győry to $K=\mathbb Q$, the single archimedean place, multiplier $b=1$ and polynomial $f=f_r$. In their notation $d=s=1$, $|D_K|=Q_S=1$, and $\widehat h=\log M_r$ where $M_r=\max(1,\max_i|[U^i]f_r|)$; the coefficients are ordinary integers. With the exponent on $4m$ harmlessly rounded upward, their bound gives
$$j\log10=h(u)\ \le\ C_r=(4m)^{10000m^4}\,M_r^{50m^4}.$$
Both $C_r$ and $M_r$ are explicitly computable integers. Since $\log10>1$, every hit in this residue satisfies the simple integer cutoff $k\le3C_r+r$. No numerical logarithms are required to implement the enumeration. [Published paper, Theorem 2.2, p. 730](https://publi.math.unideb.hu/paper/1797/download/10_5486_PMD_2013_5748.pdf#page=5) · [DOI](https://doi.org/10.5486/PMD.2013.5748)

For each residue $r$, enumerate the exponents on the stabilized class satisfying $K\le k\le3C_r+r$ and $k\equiv r\pmod 3$. Test their original triangular outputs by exact integer arithmetic. Combine these finite answers with the directly tested initial exponents and the complete progressions from square-constant rows. This terminates for every rational $P$. When a practical classification is wanted, the much smaller, case-specific bounds used for [decimal repdigits](../growth/repdigit-indices/README.md) illustrate the difference between an effective cutoff and a tractable one.

## Corollary for synchronized repeated-word constructions

Fix decimal strings $U_0,\ldots,U_s,V_1,\ldots,V_s$, with each $V_i$ nonempty, and integers $a_i\ge0,b_i$. For the admissible $k\ge0$ at which all repeat counts are nonnegative, let $W(k)$ be
$$U_0 V_1^{a_1k+b_1} U_1 \cdots V_s^{a_sk+b_s} U_s.$$
The set of $k$ for which the value $N(k)$ of this word and $D(N(k))$ are both triangular is an effectively computable union of finitely many full progressions with starting points and a completely determined finite set.

Indeed, merge the constant runs into the fixed strings, checking any permanently negative count directly. If any growing runs remain, choose the least admissible $K$ past which each growing repeat count is at least two. Leading zero padding can be removed effectively: discard all-zero initial strings and all-zero initial runs, and strip any initial zeros from the first nonzero fixed piece or from the explicitly separated first copy of the first nonzero repeated piece. If the entire word is zero its value and transform are constant. This ensures that the edge before the first significant digit is omitted.

Write $X=10^k$ and $\ell_i=|V_i|$. Appending run $i$ multiplies the value accumulated so far by $10^{\ell_i b_i}X^{\ell_i a_i}$ and adds
$$\operatorname{val}(V_i)\frac{10^{\ell_i b_i}X^{\ell_i a_i}-1}{10^{\ell_i}-1}.$$
Negative $b_i$ give rational constant coefficients. Thus $N(k)=F(X)$ for an explicit rational polynomial. For the transform, retain the first copy of each nonempty run and include all edges to and from fixed pieces. Each subsequent copy contributes the same length-$\ell_i$ block of differences, starting with its boundary edge from the previous copy's last digit. Its repeat count is $a_i k+b_i-1$, so the same formula yields $D(N(k))=G(X)$ in $\mathbb Q[X]$. Removing leading zero digits from the computed edge word has no effect on its value.

Apply the square-value algorithm separately to $8F+1$ and $8G+1$. Each has a nonzero constant term by the same 2-adic argument, since $F(10^k),G(10^k)$ are integers for all $k\ge K$. Intersect the two resulting finite-plus-periodic descriptions using congruence arithmetic, and test the finitely many earlier admissible $k$ directly. If a construction is intended to give infinitely many *distinct* triangular inputs, check that $F$ is nonconstant on the surviving tail. This decides every specified synchronized template, including its isolated hits. The existential search over all possible templates is a separate question.
