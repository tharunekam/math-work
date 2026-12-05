# Why arbitrary finite prefixes and category do not force coefficient divergence

Work in the space of infinite strictly increasing Sidon sequences of natural numbers. Basic open sets prescribe the first finitely many marks. This is the **same space** for every normalization considered below. The counterexample to a category-based inference uses genuine Sidon sets and the same all-cutoff gluing theorem.

## A stronger extension property at the cubic scale

Given any finite increasing Sidon prefix $F$ of length $f$, put $M=\max(F\cup\{0\})$. Scan $M+1,M+2,\ldots$ in order, keeping each mark whose addition preserves the Sidon property. If there are $n$ previous marks, any sufficiently large next mark is admissible, so the construction continues indefinitely. For every new mark $a_n$ (indexing from zero),
$$
a_n\le M+1+n-f+\binom{n+1}{3}.
$$

To prove this, take an integer $y$ strictly between $M$ and $a_n$. If it was rejected, every mark considered when it was rejected was smaller than $y$. A sum collision must therefore have the form $y+z=u+v$ with earlier marks $z<u\le v<y$. The double $2y$ is larger than every old sum and the other new sums are mutually distinct. Each rejected $y$ is determined by such a triple in the set of all $n$ marks before $a_n$. The number of triples of indices $i<j\le k<n$ is $\sum_{j=1}^{n-1}j(n-j)=\binom{n+1}{3}$. The other integers between $M$ and $a_n$ were selected, and there are exactly $n-f$ of those. This proves the estimate, including when the prefix is empty and the scan starts at one.

Consequently every basic open set contains a sequence satisfying
$$
\limsup_{n\to\infty}\frac{a_n}{n^3}\le\frac16,\qquad
\liminf_{x\to\infty}\frac{|A\cap[1,x]|}{x^{1/3}}\ge 6^{1/3}.
$$
Indeed, for $a_n\le x<a_{n+1}$ there are at least $n$ positive marks through $x$. Moreover, if a nonempty prefix meets $a_i\le D(i+1)^3$ at all of its indices, then the greedy completion satisfies $a_n\le(D+1)(n+1)^3$ at every index: for $n\ge f$, use $M\le D f^3$ and $1+n-f+\binom{n+1}{3}\le(n+1)^3$. The increase of the coefficient is uniform in the length and entries of the prefix.

## Category on the same space

For any increasing weight $w(x)\to\infty$, the sequences with zero lower limit of $A(x)/w(x)$ form a dense countable intersection of open sets. For integers $j,N\ge1$, prescribe that some integer $x>N$ satisfies $A(x)<w(x)/j$. A finite prefix ending past $x$ decides the count. Every basic open set permits this condition: choose $x$ so large that the existing prefix has fewer than $w(x)/j$ marks and append a new mark larger than both $x$ and twice its maximum. The prefix can always be extended further.

The same space is Baire: it is closed in $\mathbb N^\mathbb N$ with its usual complete product metric, since violation of strict increase or of the Sidon condition has a finite witness. For the cubic weight the positive-lower-limit class is therefore meager, yet the preceding explicit construction puts a sequence with the *same positive asymptotic lower bound* in every nonempty basic open set. The uniform all-cutoff formula from [the prescribed-prefix gluing theorem](UNIFORM-PREFIX.md) applies unchanged, with its density scaling factor $\rho^{-1/3}$ for this weight. All these properties coexist with bounded cubic coefficients. Thus hereditary Sidon uniqueness, uniform gluing, and Baire category alone do not imply divergence of the critical coefficients. A proof at $w(x)=\sqrt{x/\log x}$ must use a quantitative fact particular to that scale.

## The obstruction to forcing gaps inside a fixed capped tree

Fix $D>0$. In the tree of tuples obeying $a_{2^k}\le D(k+1)4^k$ at every available dyadic rank, take a prefix of length $s\ge1$ and let $k$ be the least integer with $2^k\ge s$. A gap extension with its next mark greater than $D(k+1)4^k$ excludes **every** fully $D$-capped continuation of that extended prefix: rank $2^k$ is yet to be placed and its mark is at least the next one. The above ambient density argument freely uses precisely such extensions. It gives no density statement in the compact subspace of fully $D$-capped paths. More generally a path remaining there necessarily has critical lower limit at least $\sqrt{\log4}/(2\sqrt D)$, by comparison between consecutive cutoffs. Thus forcing arbitrarily small critical lower ratios on a single path while remaining in that fixed class would already be a contradiction to the rank bounds themselves.

The quantitative prescribed-prefix constants can depend on the prefix. Forcing progressively larger gaps and switching from one coefficient to successively larger coefficients establishes no contradiction for any one fixed $D$. A genuine proof via the finite obstruction still needs, for each $D$, a horizon at which *all* $D$-capped paths terminate.

## The topological alternatives for positive critical density

Let $P$ denote paths with positive critical lower limit. The rank equivalence gives $P=\bigcup_{D=1}^\infty K_D$ with $K_D$ the compact subspace of infinite $D$-capped paths. If $P$ is nonempty, choose a path with critical lower limit $L>0$. For every fixed $c<L/\sqrt3$, $c>0$, the uniform gluing theorem puts a path of lower limit at least $c$ into every prescribed cylinder: its density is $L/\sqrt{3+6B/m}$ and $m$ may be arbitrarily large. Thus $P$ is dense in the ambient space. It is meager by the dense open sets forcing small lower ratios. It is also meager *in its own relative topology*: every nonempty ambient cylinder contains a subcylinder excluded from a given $K_D$ by a gap, and this subcylinder still intersects $P$. Consequently none of the closed sets $K_D$ has relative interior in $P$.

There is a precise descriptive-set distinction between the two cases. If nonempty, $P$ is complete among countable unions of closed sets under continuous reductions from Cantor space. To prove hardness, reduce the binary sequences with finitely many ones to $P$. Fix for each finite Sidon prefix one of its positive completions, available by density. Start with a chosen positive completion. On a zero input append its next mark, continuing on that same completion. At the $j$-th one choose an integer $x$ larger than $j$ and the final mark such that the current prefix has fewer than $w(x)/j$ marks. Append a mark beyond both $x$ and twice the previous maximum, then choose the preassigned positive completion of this enlarged prefix. Make these choices deterministic, using the least permitted integers where needed. One mark is emitted per binary digit, so the resulting map is continuous. After a last one it follows a positive completion forever. Infinitely many ones instead guarantee critical lower limit zero.

For completeness, if $E=\bigcup_j C_j$ is any countable union of increasing closed subsets of Cantor space, for a word of length $n$ record the least $j\le n$ such that its cylinder intersects $C_j$, or $n+1$ if no such $j$ exists. Along each binary path these records are nondecreasing and are bounded exactly on $E$: stabilization at $j$ implies membership of the limit point in $C_j$ by closedness. Recording a one whenever the record increases gives a continuous reduction of $E$ to the binary sequences with finitely many ones. Composition proves the stated completeness. The alternative when the root is true is simply $P=\varnothing$.

## A necessary entropy lower bound for a counterexample

There is a quantitative condition that would suffice beyond the category argument. Let $N_H(D,F)$ be the number of distinct tuples through index $2^H$ meeting every cap $D(k+1)4^k$ and beginning with $F$; consider $H$ large enough to include the prefix. Define
$$
h_F(D)=\liminf_{H\to\infty}\frac{\log(1+N_H(D,F))}{2^H}.
$$
Here the logarithm is natural. If the root is true, compactness gives $N_H(D,F)=0$ eventually for every $D$, so $h_F(D)=0$. If the root is false then, for every fixed finite Sidon prefix $F$,
$$
h_F(D)\ge \log D-O_F(1)\qquad(D\to\infty).
$$
The additive constant can be chosen independently of $F$ as $D$ grows past an explicit multiple of its largest mark. The construction already counts tuples that extend at the same coefficient to an infinite sequence.

Fix a counterexample sequence $a_i$ having dyadic coefficient $D_0$, using the finite-rank equivalence. Let $B=\max(F\cup\{1\})$, $f=|F|$, and $q\ge2$. Choose independent digits $0\le d_i<q$, put $K=3q+6B$ and $r=q+2B$, and append to $F$ the strictly increasing sequence
$$
z_i=K a_i+r+d_i.
$$
Every $z_i$ exceeds $2B$. In an equality of two tail–tail sums the difference between the two digit sums has absolute value less than $K$. Divisibility by $K$ determines equality of the base sums, and Sidon uniqueness of the $a_i$ determines their unordered pairs. Distinct tail marks differ by at least $K-q+1>B$, so two equal mixed sums have the same summands. The residues of mixed sums lie in $[r,r+q+B-1]$. Those of tail–tail sums arise from $[2r,2r+2q-2]$ modulo $K$. Its unwrapped part starts at $2r>r+q+B-1$, and any wrapped part ends at $q-2B-2<r$. This argument also covers $q\le 2B+1$, when no wrapping occurs. Old–old sums are at most $2B$ and therefore smaller than any sum using a tail mark. These cases prove the Sidon property for all digit choices.

At any dyadic index $i=2^k$ inside $F$ the resulting mark is at most $B$. Otherwise it is $z_{i-f}\le Ka_i+r+q-1$, by monotonicity. Thus a common coefficient for all digit choices is
$$
D_q=(3D_0+2)q+(6D_0+2)B.
$$
For $n=2^H+1\ge f$, the first $n$ marks record the first $n-f$ digits without loss. Each assignment extends to infinitely many full paths with the same coefficient. Consequently
$$
N_H(D_q,F)\ge q^{2^H+1-f},\qquad h_F(D_q)\ge\log q.
$$
For any integral $D$ with $q=\lfloor (D-(6D_0+2)B)/(3D_0+2)\rfloor\ge2$, monotonicity gives the same lower bound at $D$. In particular there is a constant $c$, depending only on the one putative counterexample, with $h_{F_D}(D)\ge\log D-c$ for all sufficiently large $D$, for **any moving family of finite Sidon prefixes** $F_D$ with $\max(F_D\cup\{1\})=o(D)$.

Consequently an unbounded deficit $\log D_j-h_{F_{D_j}}(D_j)$ along some integers $D_j\to\infty$ would prove the root, provided the selected prefixes have largest mark $o(D_j)$. A single fixed prefix is a special case. An upper bound on $h_F(D)$ independent of $D$ would suffice. The argument gives no such upper bound.

## Moving prefixes with controlled mean spacing

The largest-mark condition can be relaxed when the prescribed sequence itself obeys the available caps. Let $F$ be nonempty, $f=|F|$, $B=\max(F\cup\{1\})$. Assume that all dyadic ranks occurring inside $F$ meet coefficient $D$. Suppose again that a counterexample with coefficient $D_0\ge1$ exists. For every $q\ge2$ such that
$$
B\le qf,\qquad 12(D_0+1)q\le D,
$$
one has $h_F(D)\ge\log q$, already using globally extendible tuples.

To see this, first put $v_i=(2q-1)a_i+d_i$ with independent $0\le d_i<q$. The tail is increasing and Sidon by recovery of the base summand pair after division by $2q-1$. Next apply the [uniform prescribed-prefix map](UNIFORM-PREFIX.md) with $m=2B+3$, so $r=4B+3$ and $\rho<6$. Its formula $\phi(y)=y+(K-m)\lfloor y/m\rfloor+r$ shows $\phi(v_j)-\phi(v_i)\ge v_j-v_i$ for $j>i$. A gap conflicting with $F$ is at most $B$, forcing
$$
0<a_j-a_i\le\frac{B+q-1}{2q-1}.
$$
Every positive base gap occurs at most once in the Sidon sequence $a$. The number of deleted upper endpoints is therefore at most $\lfloor(B+q-1)/(2q-1)\rfloor\le f$ under $B\le qf$. The $f$ prepended marks absorb all deletions: at every index $i\ge f$ the output is at most $\phi(v_i)$ because at least $i+1$ marks from the union occur by that value.

For $i=2^k\ge f$ put $T_k=(k+1)i^2\ge f$. Since $r=4B+3\le4qf+3$ and $q\ge2$, $r/T_k\le6q$. Also $\phi(v_i)\le\rho v_i+r$ and $v_i\le(2q-1)D_0 T_k+q-1$. Thus $\phi(v_i)/T_k\le12qD_0+12q\le D$. Earlier dyadic ranks meet $D$ by the hypothesis on $F$.

For $n=2^H+1>2f$, vary the first $n-f$ labels and fix all others. All surviving marks from those first $n-f$ occur among the first $n$ output marks. Each surviving digit and its index can be recovered by inverting $\phi$ and dividing by $2q-1$. At most $f$ missing digit positions remain undetermined; their index set is known from the output. Hence each output has at most $q^f$ preimages among the $q^{n-f}$ words. This proves $N_H(D,F)\ge q^{n-2f}$. In this proof $f$ is fixed as $H\to\infty$ for each given $D$.

Taking $q=\lfloor D/(12(D_0+1))\rfloor$ now shows that **any** moving sequence of $D$-admissible prefixes with $B_D/(D|F_D|)\to0$ satisfies $h_{F_D}(D)\ge\log D-O_{D_0}(1)$ if a counterexample exists. Uniform conclusions therefore extend to prefixes whose largest mark can grow faster than $D$, subject to the stated mean-spacing hypothesis. An unbounded deficit for such a family would settle the root.

## How many consecutive terminal caps can be tested in isolation?

Even exact enumeration restricted to the last few dyadic constraints has too many solutions to prove an entropy deficit. Fix $F$ and a positive integral $D$. Put $n=2^H+1$, choose $0\le J=J(H)\le H$, and write $M=D(H-J+1)4^{H-J}$. If
$$
\frac{\sqrt{H-J+1}}{2^J}\longrightarrow\infty,
$$
then the number of tuples with prescribed prefix $F$ satisfying every cap at $k=H-J,\ldots,H$, divided logarithmically by $2^H$, tends to infinity. This covers fixed $J$ and $J\le(1/2-\varepsilon)\log_2 H$ for any fixed $0<\varepsilon<1/2$.

For the proof, take $q=2$, $d_i=0$ and the constant $K,r$ just used for $F$. Choose an odd prime $p$ within a factor of two of $\sqrt{(M-r)/(2K)}$ from below, which exists for large $M$ by Bertrand's postulate (integer rounding alters only a bounded factor). The $p$ numbers $s_j=2pj+(j^2\bmod p)$, $0\le j<p$, form a strictly increasing Sidon set in $[0,2p^2)$, as proved in [the padding construction](UNIFORM-PREFIX.md). Thus all $Ks_j+r$ are below $M$. Any $n-f$ of these $p$ marks may be appended to $F$ to produce a Sidon tuple, by the preceding sum separation. Its largest mark already obeys the *smallest* cap tested. Now $p/(n-f)\gg_{D,F}\sqrt{H-J+1}/2^J\to\infty$. For $u=n-f$ the elementary product bound $\binom pu\ge(p/u)^u$ gives
$$
\frac{1}{2^H}\log\binom{p}{n-f}\ge\frac{n-f}{2^H}\log\frac{p}{n-f}\longrightarrow\infty.
$$
These are finite tuples satisfying the specified consecutive terminal caps. The argument does not establish their extendibility at $D$ or the omitted initial caps.
