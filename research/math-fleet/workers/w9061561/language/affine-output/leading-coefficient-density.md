# A density-one set of leading coefficients for every degree

Let $T(j)=j(j+1)/2$ and let $D$ send a nonnegative integer to the number whose digits are the absolute differences of its adjacent decimal digits. There is a single set $\mathcal G$ of positive integers with the following property. For each $a\in\mathcal G$, every polynomial $S\in\mathbb Z[X]$ of positive degree with leading coefficient $a$ has only finitely many pairs $(k,i)\in\mathbb N^2$ satisfying
$$
D(T(i))=T(S(10^k)).
$$
More strongly, for every such $S$ and all sufficiently large $k$, no nonnegative integer at all maps under $D$ to $T(S(10^k))$. The exceptional leading coefficients satisfy
$$
\#\{a\le H:a\notin\mathcal G\}=O(H^{\log_{10}(8.952455)})=O(H^{0.951943}).
$$
The implicit constant is absolute. The threshold on $k$ may depend on the whole polynomial. This theorem addresses fixed polynomial families within A087597. It does not decide whether the full sequence is infinite.

## The two possible leading words

Call a decimal word physical if it occurs as consecutive absolute differences along a path of digits in $\{0,\ldots,9\}$. The path can start at any of the ten digits. Every contiguous piece of a physical word is physical. In particular the ordinary decimal digits of a nonzero output of $D$ are physical, even if leading zero differences were suppressed.

Take $\mathcal G$ to consist of the $a\ge1$ for which neither $5a^2$ nor $5a^2-1$ has a physical ordinary decimal spelling. This test is finite and independent of the degree. For $e=\deg S\ge1$ set $X=10^k$. Then
$$
T(S(X))=(5a^2)\,10^{2ek-1}+P(X),\qquad \deg P\le 2e-1,
$$
where $P(X)=T(S(X))-\frac12a^2X^{2e}$ is fixed. If $M$ is the sum of the absolute values of the coefficients of $P$, then $|P(X)|\le M X^{2e-1}$ for $X\ge1$. At every $k\ge1$ with $10^k>10M$ the integer quotient upon division by $10^{2ek-1}$ is either $5a^2$ or $5a^2-1$. The entire decimal spelling of that positive quotient is a prefix of the target. Either prefix is impossible for every $a\in\mathcal G$.

An easily recognized sufficient condition for $a\in\mathcal G$ is an occurrence of $9d9$, $1\le d\le8$, in the digits of $5a^2$. A step of nine joins zero to nine. A subsequent step of size $d$ ends at one of the interior digits $d,9-d$, where a step of nine is impossible. Removing the trailing powers of ten from $a$ gives $b$ with $10\nmid b$. For odd $b$ the last digit of $5b^2$ is five. For even $b$ with $5\nmid b$ the last nonzero digit of $5b^2$ is the units digit of $b^2/2$, either two or eight. Hence the last nonzero digit of $5a^2$ never equals nine, and every occurrence of $9d9$ also survives in $5a^2-1$. For example $a=314$ gives $492980$ and $492979$, both containing $929$. The leading coefficient $372$ gives $691920$ and $691919$, both containing $919$.

## Counting the exceptional coefficients

W109 showed that there are $O(\lambda^m)$ physical words of length $m$, for the rational value $\lambda=8952455/1000000$. Its published argument uses leading words to count individual triangular output indices. We apply the same idea to the two leading-coefficient expressions that control every polynomial degree. The existing finite-state bound and its binding to decimal walks are available in [W109's output-index note](https://github.com/tharunekam/math-work/blob/10c6121f255eb1c9949a64e682ded03cddce6b77/research/math-fleet/workers/w109/runs/a087597/digit-language/OUTPUT_INDICES.md), [word-count theorem](https://github.com/tharunekam/math-work/blob/10c6121f255eb1c9949a64e682ded03cddce6b77/research/math-fleet/workers/w109/runs/a087597/digit-language/AllLengths.lean) and [physical-walk theorem](https://github.com/tharunekam/math-work/blob/10c6121f255eb1c9949a64e682ded03cddce6b77/research/math-fleet/workers/w109/runs/a087597/digit-language/Walk.lean).

Fix a decade $10^j\le a<10^{j+1}$ and $\epsilon\in\{0,1\}$. The map
$$
a\longmapsto Q_\epsilon(a)=\left\lfloor(5a^2-\epsilon)/10^j\right\rfloor
$$
is injective since $5((a+1)^2-a^2)>10^j$. The quotient is a positive prefix with $j+1$, $j+2$ or $j+3$ digits. If $5a^2-\epsilon$ is physical, so is this prefix. Thus at most $O(\lambda^j)$ choices of $a$ per decade can pass either word test. Summing the geometric bound through $j=\lfloor\log_{10}H\rfloor$ gives $O(H^{\log_{10}\lambda})$ with $\log_{10}\lambda=0.9519421466\ldots$. Consequently $\mathcal G$ has natural density one.

There is also a self-contained density proof requiring no automaton certificate. Each disjoint triple in a physical word avoids all eight words $9d9$, $1\le d\le8$. The number of physical words of length $m=3q+r$, $0\le r<3$, is at most $992^q10^r$. Applying the same injective prefix count gives the weaker exponent $\log_{10}(992)/3=0.9988372240\ldots$, which still proves density one.

## Constant term and joint coefficient count

Let $\alpha=\log_{10}(8.952455)$. For a fixed degree $e\ge1$ and $H\ge2$, let $\mathcal E_e(H)$ consist of all integer polynomials
$
S(X)=a_0+a_1X+\cdots+a_eX^e,\qquad |a_i|\le H,\quad a_e>0,
$
such that $T(S(10^k))$ admits some nonnegative integer preimage under $D$ for arbitrarily large $k$. Then
$
|\mathcal E_e(H)|=O_e\!\left(H^{(e+1)\alpha}\right).
$
This also bounds the number of polynomials with infinitely many triangular preimages, by fixed-output finiteness. The exponent saves a power independently for each coefficient. For example for cubics it is $4\alpha=3.8077685867\ldots$ in the box of four coefficients.

The constant term has a separate direct test. Write $c=S(0)$. Since $10^k\mid S(10^k)-c$, the integer
$
T(S(10^k))-T(c)=(S(10^k)-c)(S(10^k)+c+1)/2
$
is a multiple of $10^{k-1}$. For $k\ge2$ with $10^{k-1}>T(c)$, the ordinary digits of $T(c)$ are a suffix of the target. The cases $c=0,-1$ give $T(c)=0$ and impose no obstruction by this test. Negative constants are included because $T(c)=T(-c-1)$. A physical spelling of a positive integer gives an actual input: reflect every input digit by $x\mapsto9-x$ if the path starts at zero. Thus W109's bound on triangular output indices gives only $O(H^\alpha)$ admissible choices of $c$ with $|c|\le H$. Combining the independent leading- and constant-coefficient tests alone gives the bound $O_e(H^{e-1+2\alpha})$. The full bound uses the interior decimal positions as follows.

**Integral blocks.** Put $K=k-1$, $Y=10^K$ and $Q(Y)=T(S(10Y))=\sum_{i=0}^{2e}q_iY^i$. All $q_i$ are integers: $a_0(a_0+1)$ is even and every positive-degree coefficient carries a factor $10^i$ before division by two. The leading coefficient is $q_{2e}=10^{2e}a_e^2/2\ge50$. Take $Y>1+\max_i|q_i|$. Starting with $\beta_{-1}=0$, the stable width-$K$ block at place $i<2e$ is the least nonnegative residue
$
w_i=(q_i-\beta_{i-1})\bmod Y,\qquad \beta_i=\mathbf1_{q_i-\beta_{i-1}<0}.
$
Indeed $q_i-\beta_{i-1}=w_i-\beta_iY$, and summing these identities gives the ordinary base-$Y$ expansion with top coefficient $q_{2e}-\beta_{2e-1}>0$. All interior blocks appear with their full $K$ decimal positions, including zeros.

**Choosing one coefficient.** Fix the higher coefficients $a_e,\ldots,a_{j+1}$ and consider $a_j=x$ for $j=e-1,\ldots,0$. For $i=e+j$ one has
$
q_i=A x+C,\qquad A=10^i a_e\ge1,
$
where $C$ depends only on the fixed higher coefficients. The only terms of the convolution involving $a_j$ have the other index equal to $e$. The linear part when $j=0$ uses the already fixed $a_e$. No coefficient below $j$ enters $q_i$.

Take the integer $b$ with $10^b\le A<10^{b+1}$ and take the least $t$ satisfying $10^t>20H+1$. For either candidate incoming borrow $\beta\in\{0,1\}$, the integers
$
z_x=\left\lfloor(Ax+C-\beta)/10^b\right\rfloor,\qquad -H\le x\le H,
$
are strictly increasing with $x$. Their total span is less than $20H+1$, so their residues modulo $10^t$ are distinct. For every $K\ge b+t$ the $t$ decimal digits in positions $b,\ldots,b+t-1$ of the width-$K$ block $w_i$ spell $z_x\bmod 10^t$, padded on the left with zeros. This identity includes negative $Ax+C-\beta$, because subtracting a multiple of $10^K$ changes the quotient by a multiple of $10^{K-b}$. If the target has any $D$-preimage, this whole $t$-digit subword must be physical. There are only $O(\lambda^t)=O(H^\alpha)$ such words. Taking the union over the two borrows preserves this bound for the number of possible $x$, uniformly in the fixed higher coefficients and in $C$.

For a polynomial in $\mathcal E_e(H)$ the exponent $k$ can be chosen large enough for both stability and the specified window at each stage. The leading coefficient has $O(H^\alpha)$ possibilities by the preceding leading-word count. Successively fixing the remaining $e$ coefficients now proves the joint bound.

**Finite regression.** The [reproducible JavaScript check](./coefficient-filter-regression.mjs) verifies leading prefixes, constant suffixes, affine slopes, borrow propagation and the exact position of interior subwords against directly evaluated integer targets. It covers 715 polynomials of degrees one through three, including $c=0,-1$ and other negative constants, at $k=1,\ldots,15$. The 10,725 targets gave 4,189 stable unborrowed and 4,002 stable borrowed leading prefixes, 9,100 tested suffixes, and 11,495 tested interior windows. Among those windows 4,866 had negative signed block arguments and 3,811 had an incoming borrow. Both the estimates and the fixed-output conclusion above hold without these finite cutoffs.

## Exact decision for unrestricted preimages

For any fixed positive-leading integer polynomial $Q$, the assertion that $Q(10^K)$ is a nonnegative integer output of $D$ becomes constant for all sufficiently large $K$. In particular, for every fixed index polynomial $S$, the unrestricted exponents $k$ for which $T(S(10^k))$ has a preimage form either a finite or a cofinite set. Both the finite exceptional exponents and the eventual verdict are computable from the coefficients.

To see this, follow the possible last input digits while reading a decimal difference word. Initially all ten digits are possible. With step size $u$ replace the current set by all digits at distance $u$ from any member. The operation commutes with reflection $x\mapsto9-x$, so every reachable set is reflection-symmetric. A zero step preserves the state. A nine step sends a symmetric state to $\{0,9\}$ if it contains an endpoint, and to the empty set otherwise. Both resulting states are fixed under further nine steps. Thus deleting any run of zeros preserves acceptance, as does shortening any positive run of nines to a single nine. Every accepted positive target has a genuine ordinary preimage because reflection exchanges a zero and a nine starting digit. Zero itself has one-digit preimages.

Write $Q(Y)=\sum q_iY^i$ and take
$
K\ \ge\ K_0=1+\max_i \operatorname{digits}(|q_i|+1).
$
Use the borrow expansion above. In a nonnegative block argument $w=q_i-\beta_{i-1}$ the padding consists of zeros followed by the spelling of $w$. It suffices to read just that spelling. If $w<0$, the actual width-$K$ block is $10^K-1-(-w-1)$: it consists of a positive run of nines followed by the digitwise nine-complement of the spelling of $-w-1$. Read a single nine and that complement. Both compressed blocks are independent of $K$. Read the remaining positive leading coefficient after the last borrow first, omitting it if it is zero. In that last case the next block begins with nine at the stated threshold, so there is no hidden leading-zero issue. The resulting finite difference word has exactly the eventual acceptance verdict. Direct evaluation handles all smaller $K$. For $T(S(10^k))$ use $Q(Y)=T(S(10Y))$ and $K=k-1$, checking $k=0$ separately.

The [executable classifier](./stable-polynomial-output.mjs) takes the coefficients of $S$ from its constant term to its leading term. It returns the exact early exponents, a threshold, the eventual verdict and the compressed word. For $S(X)=43-3X+8X^2$ it gives exactly $k\in\{0,1,2\}$, with no unrestricted preimage at any later exponent. The threshold is conservative and need not be the first exponent of stable behavior.

The table counts all polynomials in each full coefficient box that admit unrestricted preimages at every sufficiently large exponent. The denominator in each cell is $H(2H+1)^e$ for degree $e$ and bound $H$.

| Bound $H$ | Degree one | Degree two | Degree three |
|---|---:|---:|---:|
| 3 | 21 / 21 | 88 / 147 | 338 / 1,029 |
| 5 | 54 / 55 | 337 / 605 | 1,920 / 6,655 |
| 10 | 187 / 210 | 1,847 / 4,410 | 18,022 / 92,610 |

The classifier's self-test reproduces the table. In the $H=3$ boxes it also compares the compressed verdict to direct digit-path enumeration of the actual integer target at three consecutive stable exponents for every polynomial, for 3,591 independent comparisons.

## Finiteness at a fixed output

Fix any integer $L\ge0$. If $L>0$, write its decimal word with $\ell$ digits. Every positive $N$ with $D(N)=L$ has $h\ge1$ copies of a first digit $d\in\{1,\ldots,9\}$ followed by a suffix with $\ell$ digits. There are finitely many choices of that fixed-width suffix and its numerical value $b$. These are all possibilities because the leading zero differences arise precisely from the maximal first run. For $L=0$ set $\ell=b=0$ to obtain the repdigits. In either case
$$
9(8N+1)=A10^h+B,\qquad
A=8d10^\ell,\quad B=72b+9-8d10^\ell\equiv1\pmod8.
$$
If $N=T(i)$ this is $Y^2=A10^h+B$ with $Y=3(2i+1)$. In each class $h=3m+r$, $0\le r<3$, put $C=A10^r$. The integers $u=C10^m$ and $v=CY$ satisfy $v^2=u^3+BC^2$. The constant $BC^2$ is fixed and nonzero. For each fixed nonzero integer constant this Mordell equation has finitely many integral solutions. This gives finitely many $m$ and $i$ for each suffix, and $N=0$ adds at most one further input. The classical integral-point result is stated in [Bennett and Ghadermarzi, Section 1](https://personal.math.ubc.ca/~bennett/BeGh-LMSJCM-2015.pdf).

For a fixed polynomial only finitely many $k$ precede the explicit leading-prefix threshold. Applying the fixed-output result to each completes the finiteness statement.

## Leading coefficients with actual unrestricted preimages

The exceptional set for the unrestricted-input assertion is infinite, even when the polynomial is a monomial. Let $E$ be a nonempty finite set of even nonnegative exponents with all unordered pair sums distinct, including the diagonal sums. Put $a=\sum_{j\in E}10^j$. In $5a^2$ the diagonal terms give a digit five at distinct even positions. Each off-diagonal coefficient ten carries once to the odd position one higher than its original pair sum. The new odd positions are distinct, so all digits of $5a^2$ belong to $\{0,1,5\}$. Similarly $5a$ has only zeros and fives.

For each $d\ge1$ and all sufficiently large $k$, the two blocks of
$$
T(a10^{dk})=(5a^2)10^{2dk-1}+(5a)10^{dk-1}
$$
are disjoint. Every digit of this triangular number is at most five. Starting from input digit five, realize the prescribed differences in ordinary reading order. At each present digit $x$ one of $x$ and $9-x$ is at least five, so a next digit at any requested distance up to five is available. This gives a positive integer with exactly the required difference word. Whether the preimage is triangular is a further condition.

For an explicit quantitative supply, double the exponents in the Erdős–Turán Sidon construction used in W109's output-index note. For an odd prime $p$ set $b_i=2pi+(i^2\bmod p)$, $0\le i<p$. If $b_i+b_j=b_s+b_t$, division by $2p$ first gives $i+j=s+t$, since the remainder sums are less than $2p$. Reduction modulo $p$ then gives $i^2+j^2\equiv s^2+t^2$, hence $ij\equiv st$. The two unordered pairs agree in $\mathbb F_p$ by their equal sums and products, and therefore agree as indices. All $2b_i$ are even and less than $4p^2$. Their $2^p-1$ nonempty subsets yield distinct leading coefficients $a<10^{4p^2}$, each admitting the unrestricted preimages above at every degree.
