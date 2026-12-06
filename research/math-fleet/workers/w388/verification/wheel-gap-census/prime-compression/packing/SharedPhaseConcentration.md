# Shared old phases, residual concentration and almost-everywhere robustness

Let $I=[0,y]$, $z=\sqrt{y/\log y}$, and fix the old residues $a_p$ for $p\le z$. Write $S=S(a)$ for their survivors and $M_a(q)=\max_r|S\cap(r\bmod q)|$. Unlike the capacities in IndependentCapacityBarrier.md, every term now uses the same assignment $a$. For $1/2<\beta<1$, $w=y^\beta$, put
$$
 E_\beta(a)=\sum_{z<q\le w}\left(M_a(q)-|S|/q\right).
$$
Every choice of the remaining rows through $w$ leaves at least
$$
 |S|\left(1-\sum_{z<q\le w}1/q\right)-E_\beta(a).
$$
Consequently, if, for each fixed $\beta<1$ above $1/2$, one could prove uniformly in *all* $a$ that $E_\beta(a)\le(1-\log2+o(1))|S|$, one would obtain a genuine near-linear upper bound for the cutoff Jacobsthal function. For each such $\beta$ there would remain $(\log(1/\beta)-o(1))|S|$ sites, since the reciprocal sum tends to $\log(2\beta)$. This would give $Y(w)\ll_\varepsilon w^{1+\varepsilon}$ for every $\varepsilon>0$. The individual large-prime tail bound in IntervalSieveDensity.md is $O(y/\log^2 y)=o(W_y)$ by Banks–Ford–Tao (1.12); it yields the same conditional conclusion for the unrestricted signed $h(k)$ with $k\asymp w/\log w$. A uniform estimate of this kind for **every** old assignment remains open.

## The assertion for almost every old assignment

For each fixed $\beta\in(1/2,1)$ and $A>0$, all but an $O_{A,\beta}(y^{-A})$ fraction of old CRT assignments have
$$
 |S|=(1+o(1))yV,\qquad E_\beta(a)=o(yV),\qquad
 V=\prod_{p\le z}(1-1/p).
$$
The exceptional probability can be required to be $O(y^{-A})$ for every fixed $A$, with the same relative error $1/\log y$ in the counts. In particular **every adversarial completion** at the primes through $w$ leaves at least $(1-\log(2\beta)-o(1))yV$ sites for each such good prefix. Even after any $O(w/\log w)$ further classes at arbitrary larger primes, the same lower bound holds.

Choose the forbidden small-prime residues uniformly and independently. By CRT they are exactly a uniform translation of the reduced residue system modulo $Q=\prod_{p\le z}p$. If $q>z$ is prime and an arithmetic progression $r+qj$ has $H$ consecutive index positions, its old survivors have the same distribution as the number of units in a uniformly translated $H$-term interval. Indeed $q^{-1}$ exists modulo $Q$, and multiplying by this inverse permutes both the units and the uniform translating phase. The expectation is $\mu=HV$.

For fixed integer $m\ge1$, the Montgomery–Vaughan reduced-residue moment theorem bounds the $2m$-th central moment by $O_m(\mu+\mu^m)$. The analogous bound applies directly to $I$ itself. For $z<q\le w$, every residue progression in $I$ has $H=(y+1)/q+O(1)$ sites. In particular $\mu\gg_\beta y^{1-\beta}/\log y$. Using Markov at relative tolerance $1/\log y$ gives, uniformly over these progressions, failure probability at most $y^{-m(1-\beta)+o(1)}$. For $w<q\le y$, enclose each actual progression in one beginning at its first nonnegative representative and containing exactly $\lceil(y+1)/w\rceil+1$ consecutive quotient indices. This padding gives the same lower bound on $\mu$ for every tested progression and supplies an upper bound for its original count. The total number of tested progression/residue pairs is at most $O(y^2)$. Taking $m>(A+3)/(1-\beta)$ proves simultaneous two-sided estimates through $w$ and simultaneous padded upper estimates through $y$. No independent deviations are assumed. The same union bound works for any prescribed polynomial number of choices of interval origins, after increasing $m$.

For $z<q\le w$, uniformity gives $M_a(q)\le(1+o(1))yV/q$. Dividing by the simultaneously verified $|S|=(1+o(1))yV$, and summing with $\sum1/q=O(1)$, gives the bound on $E_\beta$. One extra prime $w<q\le y$ costs at most $(1+o(1))yV/w$, hence $O(w/\log w)$ such rows cost $o(yV)$. A prime $q>y$ has at most one member of $I$ in each class and the same total budget is also $o(yV)$. These assertions hold simultaneously over the unbounded choice of the large primes and their forbidden residues. Conditioning on an event of old prefixes of probability at least $y^{-K}$ preserves a polynomially small exception of any required fixed order by replacing $A$ with $A+K$ in the unconditioned statement.

The moment theorem is H. L. Montgomery and R. C. Vaughan, *On the distribution of reduced residues*, Annals of Mathematics 123 (1986), 311–333, https://doi.org/10.2307/1971274 . The critical survivor scale comes from W. Banks, K. Ford and T. Tao, *Large prime gaps and probabilistic models*, (1.11)–(1.12) and §2.3, https://www.ford126.web.illinois.edu/wwwpapers/gaps-model.pdf . Earlier W388 macroscopic completion estimates used the same moment method for polynomial menus of intervals. The present progression menu controls all later residue choices from the square-root prefix up to each fixed power below one, and also the unrestricted prime-divisor tail. It does not discard the exceptional prefixes in the original extremal question.

## Small exact separation of the two finite certificates

On $I=[0,6]$, take old prime $2$ and later primes $3,5$. If the surviving parity is odd the sites are $\{1,3,5\}$; each later prime row has capacity one, leaving a lower certificate of one. If the surviving parity is even the sites are $\{0,2,4,6\}$; the separate capacities are two and one, again leaving one. Thus the minimum over shared old phases is one. Independently minimizing stock and maximizing each later capacity would give $3-2-1=0$. This finite example exhibits the strict separation directly.
