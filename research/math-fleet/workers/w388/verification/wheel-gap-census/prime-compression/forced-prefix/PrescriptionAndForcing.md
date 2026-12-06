# Preserving many specified sites and forcing individual residue choices

Let $z$ be the final prime cutoff. A prescribed survivor set $D$ is admissible through $z$ if at each prime up to $z$ at least one residue misses all of $D$. A realization on a set of integer sites covers precisely the sites outside $D$ with one residue class per prime. The following are analytical deductions, with no claim of a new upstream resolution.

## A size-dependent constant for exact prescription

Take disjoint integer intervals of total cardinality $V$, each of cardinality at least $z^\alpha$, where $0<\alpha\le1$ is fixed. Their joint diameter is at most $z^C$ for fixed $C$. Suppose $D$ is an admissible subset of their union with $|D|\le z^\delta$ for a fixed $0<\delta<1$. Write $F$ for the upper function of the one-dimensional linear sieve, normalized by $F(s)=2e^\gamma/s$ for $1\le s\le3$ and $F(s)\to1$.

For every fixed $c<c(\alpha,\delta)$, all sufficiently large $z$ admit an exact realization on these intervals whenever $V\le cz$, where

$$
 c(\alpha,\delta)=
 \begin{cases}
 e^\gamma/F(\alpha/\delta),& 0<\delta\le\alpha/2,\\[2mm]
 \alpha/(2\delta),&\alpha/2\le\delta<1 .
 \end{cases}
$$

For one interval, continuity in an exponent $\alpha<1$ arbitrarily close to one gives the corresponding $c(1,\delta)$ constant at every length up to $cz$: first prescribe the desired set in an enlarged interval of length $\lfloor cz\rfloor$, then restrict the assignment to the original sites. The formulas agree at the boundary. Indeed the second formula already equals the first for $\alpha/3\le\delta\le\alpha/2$. With $|D|=z^{o(1)}$, every fixed $c<e^\gamma$ is available regardless of the fixed minimum-window exponent $\alpha>0$. Fixed-cardinality patterns can occur at superlinear scale by other arguments; the present result applies to much larger prescribed sets including $z^{o(1)}$ and fixed powers.

Choose a fixed $\rho>\delta$ sufficiently near $\delta$, set $\sigma=\min(\rho,\alpha/2)$ and $y=z/\log z$. Through $z^\sigma$, fix any classes that avoid $D$. In a window of length $L$, the count in the intersection of prescribed classes at squarefree $d$ equals $L/d+O(1)$ by CRT. Apply the ordinary upper linear sieve at level $Q=L/(\log z)^4$. Its bounded-coefficient remainder is $O(Q)$, uniformly in the origin and the class choices. The sieve parameter is at least $\alpha/\sigma-o(1)$ and is bounded above in terms of the fixed parameters. By monotonicity and continuity of $F$, the total survivor count through $z^\sigma$ is at most

$$
 (F(\alpha/\sigma)+o(1))\,V\prod_{p\le z^\sigma}(1-1/p).
$$

The relative error is uniform for all such windows and survives summation. Assign arbitrary admissible classes at the intermediate primes through $z^\rho$. For $z^\rho<p\le y$, independently choose a uniformly random class among those missing $D$. For any fixed unmarked site $n$, the product $\Delta_n=\prod_{d\in D}|n-d|$ is positive, with $\log\Delta_n\le C|D|\log z$. At any $p\nmid\Delta_n$ the chosen class hits $n$ with probability at least $1/p$. The exceptional divisors above $z^\rho$ have
$$
 \sum_{\substack{p>z^\rho\\p\mid\Delta_n}}\frac1p
 \le \frac{\log\Delta_n}{z^\rho\log(z^\rho)}
 \ll_{C,\rho} z^{\delta-\rho}=o(1).
$$
Hence the chance this site survives all these middle rows is at most
$(1+o(1))\prod_{z^\rho<p\le y}(1-1/p)$. Multiplying the two factors and applying Mertens' product gives an expected number of surviving unmarked sites at most
$$
 (e^{-\gamma}F(\alpha/\sigma)\rho/\sigma+o(1))\,V/\log z .
$$
Sending $\rho$ sufficiently close to $\delta$ makes this smaller than $(1-\epsilon)z/\log z$ for a fixed $\epsilon>0$. Select one such realization. For each surviving unmarked site at most $O_C(|D|)$ of the repair primes in $(y,z]$ divide $\Delta_n$, and these are the only choices that could hit $D$ when assigned to $n$. Since $|D|=o(z/\log z)$ and the band contains $(1+o(1))z/\log z$ distinct primes, a greedy injection assigns every missed site an eligible prime. Assign all unused primes any residue missing $D$. This realizes exactly the designated survivor set. For the subpower endpoint first choose a sufficiently small fixed positive $\delta$, and then invoke $|D|\le z^\delta$ eventually.

## Small prescribed sets can force an entire early residue vector

For every fixed $\eta>0$, any prescribed vector $(a_p)_{p\le u}$ can be forced by a set of $O_\eta(u\log u)$ protected sites lying in any single interval of length $H\ge u^{3+\eta}$ for sufficiently large $u$. More precisely, there is a globally admissible $D$ of that cardinality such that the *only* class avoiding $D$ at each prime $p\le u$ is $a_p\bmod p$. The interval's origin is arbitrary.

Choose $S=\lceil A_\eta u\log u\rceil$ and extend the early prescribed choices arbitrarily to one class at every prime up to $S$. It suffices to use a subinterval of length $\lceil u^{3+\eta}\rceil$ (or the given interval with integer rounding). Let $U$ be the sites avoiding the resulting rows. Choose a sieve level $L/(\log u)^4$ for a length-$L$ interval or quotient progression. The upper linear sieve gives $|U|\ll_\eta H/\log S$ on this subinterval. Fix any $p\le u$ and allowed residue $r\ne a_p$. Among its $H/p+O(1)$ positions, every other prime $q\le S$ excludes exactly one residue of the consecutive progression indices since $p$ is invertible modulo $q$. Prime $p$ excludes none. The lower sieve parameter is at least
$$
 \frac{\log(H/p)-O(\log\log u)}{\log S} \ge 2+\eta-o(1)>2 .
$$
The positive lower linear-sieve function and the $O(1)$ remainder per squarefree modulus give $\gg_\eta H/(p\log S)$ survivors in that class, uniformly in $p,r$, the vector and the interval origin. Omitting one Euler factor at $p$ preserves the required dimension bound uniformly, and can only increase the full product. The implicit constants can be chosen independently of any fixed choice of $A_\eta$ once $u$ is sufficiently large in terms of that choice: for example first use the weaker uniform parameter $2+\eta/2$ and the range $\log S/\log u\to1$.

Therefore one sample uniform on $U$ belongs to each permitted $(p,r)$ with probability at least $b_\eta/p$. Take $m=\lceil A_\eta u\log u\rceil$ independent samples with replacement. The probability that at least one required residue is missed is at most
$$
 \sum_{p\le u}(p-1)\exp(-b_\eta m/p)
 \le u^2\exp(-b_\eta m/u)<1
$$
for a sufficiently large fixed $A_\eta$. Use the set of distinct sites of a successful sample. It meets every permitted residue modulo each early prime and omits $a_p$. At every prime through $S$ it omits the class used to define $U$. At every larger prime it omits a class by cardinality, since $|D|\le m=S$. This proves global admissibility. At least $p-1$ sites are necessary to force the row at a single prime $p$, so the simultaneous construction is within a logarithmic factor of this basic cardinality obstruction.

The positive prescription result concerns a choice of all rows consistent with the requested survivor positions. The forcing construction exhibits patterns for which early phases have no flexibility. Neither statement establishes the growth order of $Y(z)$.

## A near-cubic alternative using the published critical survivor estimate

The footprint of the forcing construction can be brought closer to $u^3$ while the cardinality allowance increases by a logarithmic factor. Write $L=\log u$, $L_2=\log L$. One can force all the same rows with
$$
 |D|\ll uL^2/L_2,\qquad H\gg u^3 L^2/L_2^2 .
$$

For the underlying input use Theorem 1.2 of [OpenAI, *A quadratic bound for Jacobsthal's function*](https://github.com/openai/math/tree/adc7f1241b42e322a6451854ab7e4b4c146bf78a/preprints/A-quadratic-bound-for-Jacobsthals-function-September-25-2026). For all assignments through a sufficiently large $S$ it guarantees $\gg J\log\log S/(\log S)^2$ survivors on every block of its specified length $J=\lfloor S^2/(\log S)^2\rfloor$. Its main term is $JV_0/B^2$ with $B=\log S/\log w$ and $w=\log S/(\log\log S)^2$; Mertens' theorem gives the displayed lower bound. Tiling disjoint full blocks gives the same lower density up to an absolute factor in every interval of length at least $2J$. The assignment on the quotient omits the prime $p$ itself, which has already been handled by the choice of the allowed residue; adding an arbitrary class at this prime can only decrease its survivor count.

Set $S=m=\lceil A uL^2/L_2\rceil$ for a sufficiently large fixed $A$, and take $H\ge 4uJ$ after adjusting the absolute constant. Every allowed progression has at least $2J$ indices and therefore has $\gg (H/p)L_2/L^2$ survivors. The total pool is $\ll H/L$ by the ordinary upper sieve. Thus the sampling success probability for each class is $\gg L_2/(pL)$. With this $m$ the union bound is again at most $u^2\exp(-c mL_2/(uL))<1$. The selected set is globally admissible for exactly the same cardinality reason as before. The constants in the lower/upper estimates are independent of fixed $A$ for sufficiently large $u$.

François Brunel's [earlier retained-stock paragraph](https://github.com/francoisbrunel/open-math-agents/blob/12a9f5d8f7fd3a39b7e3fafe4c5c168491243bb2/research/erdos687/couverture_par_echelles_687.tex#L1107) explicitly gives the same survivor order through $\lfloor\sqrt J(\log J)^{1+8/125}/10\rfloor$. Taking $J$ a sufficiently large constant times $S^2/(\log S)^{2+16/125}$ makes that cutoff at least $S$. Adding extra rows to reach it only decreases the survivor stock. With this additional published input the sufficient footprint becomes $H\gg u^3 L^{2-16/125}/L_2^2$ at the same cardinality. No endpoint saving beyond the cited retained-stock statement is assumed.

Combining the forcing result with the positive prescription theorem also distinguishes exponentially many actual survivor sets on a common interval. Fix $0<d<1/3$, take $u=z^d$ and an interval of length $\lfloor c z\rfloor$ with fixed $0<c<c(1,d)$. Choose $d'>d$ and $\alpha<1$ sufficiently close to $d$ and $1$ respectively to retain the strict constant margin. The $O_d(u\log u)$ forcing samples are at most $z^{d'}$ sites, and the interval length exceeds $u^{3+\eta}$ for some fixed $\eta>0$. Each of the $\prod_{p\le u}p$ original vectors therefore has a **different** globally admissible set which both forces it and occurs as the exact holes at cutoff $z$. A set forcing one vector cannot force a distinct vector. This gives at least $\exp((1+o(1))u)$ distinct realized patterns of the stated size by the prime number theorem. The bound records the encodable early prime classes.

## Exact width for determining an early vector from positive observations alone

Let $P(u)=\prod_{p\le u}p$, assume $u\ge2$, and let $j(Q)$ be the least positive length of an integer interval guaranteed to contain an integer coprime to $Q$, with $j(1)=1$. Define $W(u)$ to be the least $H$ such that for every early vector, its surviving sites in an interval of length $H$ force every one of that vector's residue choices. The test asks only whether another vector *spares all the same positive sites*. It may spare additional sites. There is no requirement in this definition that the observed survivors themselves be globally admissible, or that few observations suffice. Either fixing the interval or allowing arbitrary starting points gives the same $W(u)$ since the phase vector is unrestricted.

There is an exact finite formula
$$
        W(u)=\max_{p\le u,\ p\ {\rm prime}}p\,j(P(u)/p).
$$
Fix an assignment, a prime $p\le u$, and any residue $r$ other than its assigned class modulo $p$. Along the sites $r+pj$ the $p$-row misses identically, and each other early prime rules out a single residue of the consecutive index $j$. As $p$ is invertible modulo each of those primes, the corresponding forbidden residues on $j$ can take arbitrary values independently when the original rows vary. By CRT a block of $j(P(u)/p)$ consecutive indices must contain a survivor; a block of length at most $j(P(u)/p)-1$ can be made to contain none. Thus if $H\ge p\,j(P(u)/p)$ each residue $r$ occurs sufficiently many times and is witnessed among the survivors. If $H<p\,j(P(u)/p)$, choose a residue occurring only $\lfloor H/p\rfloor$ times, give the $p$-row a different residue, and choose the other phases to cover that entire progression. That allowed class $r$ is then absent among the surviving sites and could have replaced the original $p$-row while preserving all positive observations. Taking all $p$ proves the formula. Equivalently, after aligning the old vector by CRT, the coprime integers in each nonzero residue modulo $p$ are an affine image with scale $p$ of the integers coprime to $P(u)/p$. This viewpoint gives the same maximal spacing.

For the $i$-th prime $p_i$, monotonicity of $j$ under divisibility gives the sandwich, for $i\ge2$,
$$
  p_i\big(Y(p_{i-1})+1\big) \le W(p_i)
  \le p_i\big(Y(p_i)+1\big).
$$
The lower endpoint takes the omitted prime to be $p_i$; the upper bound need not assume that the last prime attains the maximum. The pin records the standard $j(P(v))=Y(v)+1$ identity. As $p_i/p_{i-1}\to1$, the upper and lower logarithmic growth exponents of $W$ equal one plus their respective counterparts for $Y$. This uses only an index shift for each limsup or liminf, even if a few successive maxima have large local jumps. If $Y(x)=\Theta(f(x))$ with $f$ nondecreasing and doubling-comparable, the sandwich gives $W(x)=\Theta(xf(x))$. Conversely, under the same regularity $W(x)=\Theta(xf(x))$ bounds $Y(p_i)+1$ between $W(p_i)/p_i$ and $W(p_{i+1})/p_{i+1}$, hence $Y(x)=\Theta(f(x))$ for unbounded $f$. The explicit growth of either function remains open.

Any sufficient width for a *globally* admissible set that forces every possible vector is at least $W(u)$. In particular the published tilted lower bound for $Y$ gives a lower order $\gg u^2\log u/\log_3u$ on this stronger width, with $\log_3u=\log\log\log u$, while the construction above gives a near-cubic sufficient width and a specified sample size. Direct enumeration of the reduced residue systems in the exact finite formula yields $W(2),W(3),W(5),W(7),W(11),W(13),W(17),W(19)=2,6,20,42,110,182,374,494$. [forcing-small.json](forcing-small.json) records every omitted-prime gap and a starting residue of a maximal cyclic gap. This computation uses the complete circular sequence. It does not assume a universal identity $W(p_i)=p_i j(P(p_{i-1}))$.

## Provenance

François Brunel's [prescribed-site argument and its preceding protected-test analysis](https://github.com/francoisbrunel/open-math-agents/blob/12a9f5d8f7fd3a39b7e3fafe4c5c168491243bb2/research/erdos687/couverture_par_echelles_687.tex#L10491) supply the two ingredients combined here. His manuscript gives the sufficient constant $\alpha/2$ for arbitrary admissible patterns in windows of minimum length $z^\alpha$ and suitable joint diameter. Its individual-site and density-sensitive calculations use a product of differences to bound the cost of random rows conditioned to miss protected points. His unrestricted mean repair argument also records the constant $e^\gamma$ without protected sites. The displayed interpolation explicitly estimates the early density before applying that product-of-differences bound, and uses polynomially many protected sites when $\delta>0$. The complementary full-prefix forcing statement uses standard one-dimensional sieve estimates and the elementary sampling bound. No priority is asserted.

The normalization of the linear sieve and the bounded-coefficient remainder can be found, for example, in [Matomäki's sieve lemma, Lemma 2](https://users.utu.fi/ksmato/wp-content/uploads/sites/1432/2025/04/Goldbach_k2pl2p1.pdf). See also [Tao's exposition, Theorem 2](https://terrytao.wordpress.com/2015/01/29/254a-supplement-5-the-linear-sieve-and-chens-theorem-optional/).
