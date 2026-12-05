# What the proposed primorial empty-window rates imply

Write $P_x=\prod_{p\le x}p$, $\vartheta(x)=\log P_x$, and $F_x(h)=E_x(h)/P_x$. The probability is over a uniform start in $\mathbf Z/P_x\mathbf Z$. Equivalently, CRT makes every forbidden residue $a_p\bmod p$ independent and uniform. Let $Y(w)$ be the longest interval coverable using the primes through $w$. All logarithms below are natural unless a base is indicated.

**Two conclusions.** A positive exponential rate at even one of the proposed fixed lengths $h\sim\alpha x\log x$ implies $Y(w)=O(w\log w)$, stronger than the original conjecture. The diagonal rate at length $X$, with an exponent $X^{1-\eta}$ for every fixed $\eta>0$, is equivalent to the original conjecture. The latter equivalence follows from an elementary extension of a covering in one direction and bounded differences applied to a partially sieved interval in the other.

## One fixed short-window rate

For $w\le x$ and every $h$, extending smaller-prime profiles gives the exact inequality

$$
F_x(h)\ \ge\ F_w(h).
$$

Indeed, each good residue modulo $P_w$ has $P_x/P_w$ lifts, and all covered sites remain covered in every lift. In particular, whenever $h\le Y(w)$,

$$
E_x(h)P_w\ \ge\ P_x. \tag{1}
$$

Suppose $h(x)/(x\log x)\to\alpha>0$, and $F_x(h(x))\le e^{-Tx}$ for all sufficiently large integers $x$, for one fixed $T$ with $0<T<1$. Fix $0<\lambda<T$ and take $x=\lceil w/\lambda\rceil$. If $Y(w)\ge h(x)$, (1) implies $\vartheta(w)\ge T x$. Since $\vartheta(w)/x\to\lambda$ by the prime number theorem, this fails eventually. Consequently $Y(w)<h(\lceil w/\lambda\rceil)$ eventually, and

$$
\limsup_{w\to\infty}\frac{Y(w)}{w\log w}\le\frac{\alpha}{\lambda}.
$$

Taking $\lambda\uparrow T$ gives $\alpha/T$. For the proposed R5 inequality, a **single** fixed pair $k\ge2$, $j\ge0$ supplies

$$
\alpha=\frac{1}{8k(j+2)\log 2},\qquad T=\frac{\log2}{2^j},\qquad
\limsup\frac{Y(w)}{w\log w}\le \frac{2^j}{8k(j+2)(\log2)^2}.
$$

The existential choice of $j$ can vary without bound as a function of $k$. The displayed constants therefore give a finite upper bound for the limsup on fixing one $k$. They need not tend to zero when $k$ varies. The same-cutoff transfer hypothesis in the proposed two-premise reduction is dispensable for this implication.

There is also an entirely integral implication. Put $x=2^{j+2}w$ for $w\ge1$. By $P_w\le4^w$, one has $P_w^{2^j}<2^x$. If $Y(w)\ge h(x)$, then (1) yields $P_x^{2^j}\le E_x(h(x))^{2^j}P_w^{2^j}<2^x E_x(h(x))^{2^j}$, contrary to the asserted upper bound. Thus $Y(w)<h(2^{j+2}w)$ eventually, which already gives $Y(w)=O_{k,j}(w\log w)$. The pinned lemma for the primorial bound is `primorial_le_four_pow`. [Mathlib, Primorial.lean](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/NumberTheory/Primorial.lean#L122-L147)

## Lower bounds, high moments, and a conditional obstruction

The Ford–Green–Konyagin–Maynard–Tao construction gives $Y(w)\gg w\log w\,\log_3 w/\log_2 w$. Its guaranteed length divided by $w\log w$ tends to zero. The result controls the existence of a covering. By itself it gives neither an empty interval at a prescribed positive coefficient $\alpha$ nor a count of exponentially many such intervals. The proposed inequality $Y(w)=O(w\log w)$ is compatible with this unconditional lower bound. [FGKMT, equation (1.1)](https://www.ford126.web.illinois.edu/wwwpapers/primegaps2.pdf#page=4)

Banks–Ford–Tao define $W_y$ as the minimum count surviving primes up to $\sqrt{y/\log y}$. Their equation (1.12) bounds it between $(4+o(1))y\log_2 y/\log^2y$ and $(1+o(1))y/\log y$. For $y\sim\alpha x\log x$ these scales are respectively of order $x\log_2 x/\log x$ and $x$. The cutoff is of order $\sqrt x$, whereas $F_x(y)$ counts a zero after sieving to $x$. Their random model also uses independent residue classes, but its largest-gap theorem evaluates a different moving cutoff and an extremal function built from $W_y$. Its stated estimate does not give the rate in (1). Section 2.3 illustrates the distinction: even a conjectural uniform $W_y\ge a y/\log y$ gives by their argument $J(w)\ll w^{1+e^{-a/2}+o(1)}$. [BFT, equations (1.11)–(1.14), Theorem 1.1 and §2.3](https://doi.org/10.1007/s00222-023-01199-0)

A stronger unconditional upper estimate does follow from BFT's Corollary 6.2. With $y=h-1$, the auxiliary parameter in (5.2) can be chosen as $\exp(A\sqrt{W_y\log y})$ for any fixed $A>0$. Emptiness through $x\le y^8$ implies emptiness through $y^8$, which the corollary bounds uniformly in the initial residues. For fixed $\alpha>0$ and $h\sim\alpha x\log x$ this gives $F_x(h)\le\exp(-K\sqrt{x\log\log x})$ eventually for every fixed $K>0$. The exponent remains sublinear in $x$. [Derivation with exact endpoints and error dependence](UNCONDITIONAL-DIAGONAL.md)\n\nA quantitative unconditional consequence for the correct statistic follows from Montgomery–Vaughan. If $S$ counts units in a length-$h$ interval at a uniform phase modulo any $q$ and $\mu=h\varphi(q)/q$, their fixed-order central-moment inequality gives $\mathbb E(S-\mu)^{2m}\ll_m \mu+\mu^m$. Therefore $\Pr(S=0)\ll_m \mu^{1-2m}+\mu^{-m}$. For $q=P_x$ and $h\sim\alpha x\log x$, Mertens' product theorem gives $\mu\sim\alpha e^{-\gamma}x$. Hence $F_x(h)\ll_{\alpha,A} x^{-A}$ for every fixed $A$. The constants may depend on the moment order. This does not justify taking the order proportional to $x$ to obtain $e^{-Tx}$. [Montgomery and Vaughan, *On the distribution of reduced residues*](https://annals.math.princeton.edu/1986/123-2/p04) · [Precisely stated moment bound, §1.1](https://www.research-collection.ethz.ch/server/api/core/bitstreams/96911a52-6551-47df-a9e3-8ae065a7412b/content#page=3)

Ford's theorem gives a concrete consequence of the fixed-rate hypothesis for the least prime $L(q,b)$ in any reduced residue class. His Theorem 1.1 gives $J(u)\ge(M-b)/q$ whenever the progression has no prime up to $M$, where $u$ is the least integer strictly exceeding $2\sqrt M$. Up to the harmless endpoint convention, $J=Y+1$. Assuming the fixed rate, write $J(u)\le C u\log u$. Choosing $M=A q^2(\log q)^2$ for one sufficiently large constant $A=A(C)$ contradicts absence of a prime up to $M$ for all large $q$. Indeed the lower bound is of order $Aq(\log q)^2$ and the upper bound is at most a constant times $C\sqrt A q(\log q)^2$. Thus $L(q,b)\ll q^2(\log q)^2$ uniformly. [Ford, Theorem 1.1 and Corollary 1.2](https://www.ford126.web.illinois.edu/wwwpapers/gaps_siegel_note.pdf#page=2)

There is a conditional counterexample. Suppose there are real primitive characters of unbounded conductor $q$ with a real zero $1-d_q$ and $d_q(\log q)^2\to0$. At $M=q^B$ for sufficiently large absolute $B>2$, Ford's Proposition 1.3 bounds $\pi(M;q,b)\ll d_q M/\varphi(q)$ for a class with $\chi(b)=1$. Take $b=1$ and $d'=\max(Cd_q,(\log q)^{-3})$, with $C$ absorbing the implied constant. Then $d'(\log q)^2\to0$. The least qualifying integer $u$ in Ford's Theorem 1.1 satisfies $u\asymp d'(M/q)\log q$ and $\log u\asymp\log q$. Indeed $d'M/q$ is between $q^{B-1}/(\log q)^3$ and $q^{B-1}$, the constraint $u/\log u\ge10d'M/q$ has this solution size, and $2\sqrt M$ is smaller for large $q$. Thus $J(u)/(u\log u)\gg1/(d'(\log q)^2)\to\infty$. This rules out every positive fixed coefficient/rate pair, assuming this particular exceptional-zero sequence. The published proof obtains Jacobsthal coverings in Theorem 1.1; a prime-gap lower bound alone would not imply a Jacobsthal lower bound. No unconditional exceptional-zero sequence is known. [Ford, Proposition 1.3 and argument for Theorem 1.4](https://www.ford126.web.illinois.edu/wwwpapers/gaps_siegel_note.pdf#page=3)

## The diagonal frequency criterion

Consider the following assertion, with $X$ taking integer values:

$$
\forall\,0<\eta<1,\quad F_X(X)\le \exp(-X^{1-\eta})
\quad\hbox{for all sufficiently large }X. \tag{D}
$$

It is equivalent to the original conjecture that $Y(w)=O_\varepsilon(w^{1+\varepsilon})$ for every fixed $\varepsilon>0$.

**From (D) to the covering bound.** Take $X=Y(w)$ when $Y(w)\ge w$. Then $Y(w)\ge X$ and $w\le X$, so (1) gives $F_X(X)\ge1/P_w$. Eventually $X^{1-\eta}\le\vartheta(w)\le(\log 4)w$. Thus $Y(w)\ll_\eta w^{1/(1-\eta)}$. The other case $Y(w)<w$ is immediate. For each desired exponent $1+\varepsilon$, choose $\eta<\varepsilon/(1+\varepsilon)$.

For an integer formulation let $d_r(X)$ be the largest integer with $d_r(X)^r\le X^{r-1}$. Require $2^{d_r(X)}E_X(X)\le P_X$ eventually for every integer $r\ge2$. This is equivalent to (D) as a family of eventual bounds: the exponents $1-1/r$ approach $1$ and leave slack to absorb the floor and the factor $\log2$. At $X=Y(w)\ge w$ formula (1) gives $2^{d_r(X)}\le P_w\le4^w$, hence $d_r(X)\le2w$ and $X^{r-1}<(2w+1)^r$. For the integer target $Y(w)^k\le w^{k+1}$, take $r-1>k$ so that the fixed factor is absorbed at large $w$.

**From the covering bound to (D).** Fix $0<\eta<1$. Choose $0<\delta<\eta/4$, put $z=\lfloor X^{1-\delta}\rfloor$, and $t=\lfloor X^{1-\delta/2}\rfloor$. The conjectured bound with any fixed $\varepsilon'>0$ satisfying $(1-\delta/2)(1+\varepsilon')<1$ gives $Y(t)<X$ eventually.

Freeze any residue assignment at the primes $p\le z$, and let $m$ count the surviving sites in $[1,X]$. One must have $m>\pi(t)-\pi(z)$. Otherwise match a distinct unused prime $z<p\le t$ to each survivor and choose its forbidden residue to hit that site. This covers the entire length $X$ at cutoff $t$, contradicting $Y(t)<X$. Chebyshev's lower bound $\pi(t)\gg t/\log t$ and $\pi(z)\le z=o(t/\log t)$ now give, uniformly in the frozen assignment,

$$
m\gg_\delta X^{1-\delta/2}/\log X. \tag{2}
$$

Independently choose the remaining residues at $z<p\le X$. Let $S$ count the sites surviving them all. Linearity of expectation gives $\mu=\mathbb E[S\mid\text{frozen residues}]=m\prod_{z<p\le X}(1-1/p)$. The elementary lower bound $\prod_{z<p\le X}(1-1/p)\ge\prod_{z<n\le X}(1-1/n)=z/X$ already suffices. Thus $\mu\gg_\delta X^{1-3\delta/2}/\log X$.

Holding all other residues fixed, a change at $p$ changes $S$ by at most $\lceil X/p\rceil$. To see this, delete the $p$-condition temporarily. The two possible counts are the resulting survivor count minus the occupancy of one residue class or the other. Each occupancy is at most $\lceil X/p\rceil$. For $p\le X$ this is at most $2X/p$, and $\sum_{n>z}n^{-2}\le1/z$. Hence the sum of the squared coordinate bounds is at most $4X^2/z$. The lower-tail bounded-differences inequality now gives

$$
\Pr[S=0\mid\text{frozen residues}]
\le \exp\!\left(-\frac{2\mu^2}{4X^2/z}\right)
\le \exp\!\left(-c_\delta X^{1-4\delta}/(\log X)^2\right)
\le \exp(-X^{1-\eta})
$$

for sufficiently large $X$. This bound is uniform in the frozen residues, so averaging proves (D). Using Mertens instead gives $\mu\gg_\delta m$ and an exponent $1-2\delta$ up to logarithmic factors. [Bounded-differences inequality, Proposition 3, applied to $-S$](https://courses.grainger.illinois.edu/ece543/sp2017/supplement1.pdf#page=4)

The diagonal equivalence gives a different statement of the same open problem. Proving its upper rate unconditionally still requires a new argument. The fixed-rate and diagonal implications above were derived from the finite extension inequality and the cited standard inputs. A targeted search of the BFT and Ford papers and of literature on Jacobsthal's function and random sieve gaps did not locate the precise diagonal equivalence; this scoped search does not establish publication priority.
