# Near-perfect Fourier peaks must have small rational denominator

Suppose a length-$n$ ordinary B₃ row $a_1<\cdots<a_n$ has the one-based prefix bounds $a_i-a_1\le D i^3$. Write $F_n(\theta)=\sum_{i=1}^n e^{2\pi\mathrm i a_i\theta}$ and $P=51/50$. Across any family of such finite rows with $n\to\infty$, if $|F_n(\theta_n)|/n\to1$, then along a subsequence
$$
 \theta_n=h/q+o(n^{-3})\pmod{1},\qquad
 \gcd(h,q)=1,\qquad 1\le q\le D/P .
$$
Equivalently, if the set of these rational points is nonempty, the distance of $\theta_n$ from it is $o(n^{-3})$ on the full family. The conclusion combines Fourier concentration with a moving rank obstruction at every integer dilation. The bound on $q$ uses the written all-dilation 51/50 shell in [ClampedCubicWindows.md](ClampedCubicWindows.md). Its integer calculations have two independent exact replays; the full numerical shell still awaits Lean integration.

**In particular at $D=2$ the only permitted rational point is zero.** For every $u>0$, some $\epsilon(u)>0$ and $n_0(u)$ work for all such rows:
$$
 n\ge n_0(u),\ n^3\|\theta\|\ge u\quad\Longrightarrow\quad
 |F_n(\theta)|\le(1-\epsilon(u))n .
$$
The height bound must hold at the earlier ranks as well. A diameter bound at the terminal rank alone permits modular replicas. This is a restriction on actual bounded-cubic candidates, in addition to the nested Fourier feedback in [NextRankRadialPredictor.md](NextRankRadialPredictor.md).

## A uniform bound on separated peaks

After translating the frequencies by $-a_1$, the normalized sum has Lipschitz constant at most $2\pi Dn^3$. Around each point where it has modulus at least $1/2$, its modulus is at least $1/4$ on a circular arc of radius $\rho=1/(32Dn^3)$. The integral of its sixth power is at most $6/n^3$ by B₃. Therefore a family of such points separated by $2\rho$ has at most $393216D$ members. All constants here are deliberately rounded outward.

If the modulus is $1-\epsilon$ at $\theta$, let $\omega$ be the phase of the sample mean of the $n$ unit complex numbers. Their mean squared distance from $\omega$ is $2\epsilon$. The telescoping bound $|z^k-\omega^k|\le k|z-\omega|$ on the unit circle implies $|F_n(k\theta)|/n\ge1-k^2\epsilon$. Along a sequence tending to perfect coherence, every fixed finite set of multiples is thus eventually above $1/2$.

Choose an integer $Q>393216D$. Among $0,\theta_n,\ldots,Q\theta_n$ two points are within $2\rho$. Pass to a subsequence on which their nonzero index difference $q'\le Q$ is fixed. Then $n^3\|q'\theta_n\|\le1/(16D)$. In fact this quantity tends to zero on this subsequence. If it exceeded some $v>0$ infinitely often, choose a fixed integer $b$ with $bv>1/(16D)$. The $Q+1$ multiples $0,bq'\theta_n,\ldots,Qbq'\theta_n$ would eventually be pairwise $2\rho$-separated and all above $1/2$. Here $q'\theta_n$ is within $O(n^{-3})$ of an integer, so these fixed multiples have no wrap in their mutual distances once $n$ is large. This contradicts the packing bound.

Taking a further subsequence gives a fixed reduced $h/q$ with $\theta_n=h/q+o(n^{-3})$. Translation by $-a_1$ and the terminal diameter bound make the normalized Fourier magnitude at $h/q$ tend to one. The empirical proportions in the $q$ residue classes form a compact simplex; equality in the triangle inequality for the distinct $q$-th roots of unity is possible only at a vertex. Thus a single residue class contains $n-o(n)$ sites, after at most another finite subsequence selection. When $q=1$ this last statement is automatic.

## Applying the earlier prefix deadlines

Suppose $m$ sites of the translated row lie in residue $r\bmod q$ and $k=n-m$ lie outside it. List these $m$ sites in order as $r+qb_j$ with $b_j\ge0$. This is an ordinary B₃ row, and its $j$th site has original rank at most $j+k$. Hence $qb_j\le D(j+k)^3$ for $1\le j\le m$. For $m\ge8192000$ take $d=\lfloor m/2000\rfloor\ge4096$. The 51/50 shell gives $16d\le j\le2000d\le m$ and $b_j>Pj^3$. A finite B₃ row can also be extended greedily past its last point when applying an infinite-row version of the shell: at each extension finitely many nontrivial coefficient relations forbid finitely many values. Thus whenever $qP>D$,
$$
 k>\big((qP/D)^{1/3}-1\big)\,16\lfloor m/2000\rfloor .
$$
The preceding concentration $m=n-o(n)$ is incompatible with this inequality. This proves the denominator bound. If the scaled distance from the finite list of rationals did not tend to zero, a violating subsequence could undergo the same argument, proving the full-family assertion. The uniform gap at $D=2$ follows by contradiction with rows and angles tending to perfect coherence.

At $D=2$ the exclusion is effective for **every** $q\ge2$ and residue class. Since $50\cdot152^3=175590400<175590501=51\cdot151^3$, we have $j<151k$ at the shell witness. The integers then satisfy $16\lfloor m/2000\rfloor\le151k-1$ and
$$
 n=m+k\le18876\,k+1874 .
$$
For $n\ge16384000$ this upper bound on $n$ in terms of omitted sites holds for every residue: either $m\ge8192000$ and the shell applies, or $k>n/2$ already. In particular, no single nontrivial residue class can capture an asymptotic proportion greater than $1-1/18876$ of any such family. 

There is a stronger asymptotic constant at an independently specified, larger length. Put $N_* = 2^{45}$ and $R_*=17769884893$. The explicit displaced grid in [the finite packing source](finite-packing/DisplacedPhysicalWindow.lean) gives for any integer $t\ge1$ a rank $1\le j\le tN_*$ with $b_j>(j+tR_*)^3$. This is the unshifted invocation of the grid's offset violation; its rank endpoints are $0,2^{45}$ and its displacement is $17769884893$. At $D=2$ and $q\ge2$ we have $b_j\le(j+k)^3$. Taking $t=\lfloor m/N_*\rfloor$ gives
$
 k>17769884893\lfloor m/2^{45}\rfloor\qquad(m\ge2^{45}).
$
Accordingly the lower limiting omitted proportion is at least $17769884893/(2^{45}+17769884893)>0.00050479$. For $m<2^{45}$ the bound from this grid makes no assertion. This argument also isolates the principal near-perfect peak at $D=2$ without using the 51/50 energy shell.

A separate [1,200-slot displaced energy certificate](ShiftedCubicBudget.md) sharpens the numerical occupancy to $n<1201k$ for every $n\ge1201\cdot2^{20}$. It has an independent exact ordered-pair replay and a proof for all dilations. Its numerical energy argument has not been translated into Lean.

### An explicit gap at price two

One may remove the compactness step at $D=2$. Given $u>0$ take $Q=786434$, $\delta=1/1201$, $\eta_0=1/(400Q^2)$, $r=\min(u/2,\eta_0/64)$, and $b=\lceil 1/(32r)\rceil+1$. It suffices to take
$
 \epsilon=\min\{\eta_0/4,\;1/(2Q^4b^2)\},\qquad
 n\ge1259339776,\qquad n^3>Qb .
$
If $|F_n(\theta)|/n\ge1-\epsilon$, all multiples through $Q^2b$ have magnitude at least $1/2$. Packing first gives $q'\le Q$ with $\|q'\theta\|\le1/(32n^3)$. If $\|q'\theta\|>r/n^3$, the $Q+1$ multiples of $bq'\theta$ would be $1/(32n^3)$-separated without wrap, contradicting packing. Thus $\theta$ is within $r/n^3$ of a reduced $h/q$, $q\le Q$. If $q\ge2$, the occupancy estimate gives each residue mass at most $1-\delta$. For its distinct phases, expanding the squared magnitude gives
$
 |F_n(h/q)/n|^2\le 1-4\delta(1-\delta)\sin^2(\pi/q).
$
Indeed $\sum p_i^2\le(1-\delta)^2+\delta^2$ and the minimum nonzero phase separation is $2\sin(\pi/q)$. The gap in magnitude from one is therefore at least $2\delta(1-\delta)\sin^2(\pi/q)\ge 8\delta(1-\delta)/Q^2>\eta_0$. Translating the row to start at zero, the Fourier magnitude changes by at most $4\pi r<\eta_0/4$ between $\theta$ and $h/q$, which excludes $q\ge2$. Thus $n^3\|\theta\|\le r<u$. This gives explicit constants even for angles varying with the tested prefix.

The Fourier peak statement rules out *near-perfect* nonprincipal alignment. The root still requires a contradiction at every bounded cubic price, or an actual infinite row meeting one.
