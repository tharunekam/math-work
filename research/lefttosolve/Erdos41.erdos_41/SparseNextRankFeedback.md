# A sparse ordinary B₃ sequence with persistent next-rank feedback

There is an infinite integer B₃ sequence with $a_n/n^3\to\infty$ which nevertheless produces the bounded radial feedback in [NextRankRadialPredictor.md](NextRankRadialPredictor.md) at the parameter $D=2$. Write $Y_n=|F_n|^2/n$ for uniform circle frequency, $K=1024$, and $G=6(1024/1025)^4$. Its deficit $G-\mathbb E[Y_n^3e^{-Y_n/K}]$ has lower limit greater than $1/80$. On every moving interval of ranks whose endpoint ratio tends to infinity its harmonic average has lower limit greater than $7/90$. In particular the signed next-rank sum in that note has logarithmic growth on this sparse row as well. Any proof using this test must exploit the physical height budget in addition to its feedback conclusion.

## The integer row

At scale $M=4^j$ take a Bose–Chowla modular B₃ set of size $M$ modulo $L=M^3-1$. Concretely these are the discrete logarithms of $\xi+t$, $t\in\mathbb F_M$, for $\xi$ of degree three over $\mathbb F_M$ and a primitive generator of the extension field. Equality of three logarithmic sums gives an equality of two monic cubic products at $\xi$. Their difference has degree at most two, so the factors agree.

After multiplying the logarithms by a unit modulo $L$ we may take representatives in $[0,L)$ whose normalized counting measures tend to Lebesgue measure on $[0,1]$ as $j\to\infty$. Indeed if $F$ is the modular Fourier sum then $\sum_{k\bmod L}|F(k)|^6\le 6LM^3$ by modular B₃. At most $O(\epsilon^{-6})$ modes have $|F(k)|>\epsilon M$. For fixed nonzero integer $h$ the orbit under multiplication by a unit has size $\varphi(L/\gcd(h,L))\to\infty$. A union bound followed by diagonalization makes every fixed nonzero normalized Fourier coefficient tend to zero. Sorting the representatives, the first $\beta M+o(M)$ have normalized measure converging weakly to Lebesgue measure restricted to $[0,\beta]$, also when the fractions vary with limit $\beta$.

If all old sites are at most $V$, append the new representatives $b$ as $w(T+b)$ with integers $w>3V+3$, $T>3L+3$. Comparison modulo $w$ makes the old sums equal as integers. The ranges of sums of $k$ new terms, $k=0,1,2,3$, are disjoint after this cancellation, so the numbers of new terms match. B₃ within each alphabet then identifies both multisets, using padding within that alphabet for a common smaller order. The new sites are strictly beyond the old. Increasing $w$ further at each stage forces $a_n/n^3\to\infty$ for the entire row.

## Sixth moment lost from a bounded test

For the block at scale $M$, let $H=M^2$ and $g(\theta)=H^{-2}|\sum_{s<H}e^{2\pi\mathrm i s w\theta}|^2$. Thus $0\le g\le1$, $\int g=1/H$, and its Fourier coefficients are nonnegative. Those of the full squared sixth magnitude $|F_n|^6$ count representations and dominate the coefficients for any subblock alone. Therefore $\int g|F_n|^6\ge\int g|F_{\rm block}|^6$ for the current partial block, and likewise using the previous complete block with its own $g$.

For the current portion with fraction tending to $\beta$, change the variable to the undilated circle coordinate $w\theta$. On $|\theta|\le R/L$ in that coordinate the kernel tends uniformly to one for each fixed $R$. The normalized Fourier sum there tends, after removing its translation phase, to $\int_0^\beta e^{2\pi\mathrm i u x}\,dx$ with $u=L\theta$. With $M^3/L\to1$, first letting $M$ and then $R$ increase gives
$$
 \liminf M^{-3}\int g|F_{\rm block}|^6\ge
 \int_{\mathbb R}\left|\int_0^\beta e^{2\pi\mathrm i ux}\,dx\right|^6du
   =\frac{11}{20}\beta^5.
$$
The constant is the squared integral of the density of a sum of three independent uniforms on $[0,1]$. Plancherel and integration of its three quadratic pieces give $11/20$. A previous complete block has size $M/4$, giving $1/64$ in place of $\beta^5$ when measured in the same $M^{-3}$ units.

Before the current block the row has $M/3+o(M)$ sites. Along any subsequence with $n/M\to 1/3+\beta$, pass to a weak limit $Y$ of $Y_n$. The Sidon fourth moments and bounded B₃ sixth moments give $\mathbb EY^2=2$. For fixed $B$ one has
$$
 \mathbb E[Y_n^3-\min(Y_n^3,B)]\ge \mathbb E[gY_n^3]-B/H .
$$
Apply this to whichever of the two blocks has the larger bound, then pass to the limit and let $B$ increase. Since $\mathbb E Y_n^3\le6$, it follows that
$$
 t=\mathbb E Y^3 \le 6-e(\beta),\qquad
 e(\beta)=\frac{11}{20}\frac{\max(1/64,\beta^5)}{(1/3+\beta)^3}.
$$
The payoff $y^3e^{-y/K}$ is bounded, so its expectations pass to the limit. Using $e^{-y/K}\le1/(1+y/K)$ and concavity of $y/(1+y/K)$ under the probability measure $Y^2dP/2$ gives
$$
 \mathbb E[Y^3e^{-Y/K}]\le p(t),\qquad p(t)=\frac{t}{1+t/2048}.
$$

## Checked bounds at the actual predictor parameter

The minimum of $e$ is reached at $\beta=4^{-3/5}<7/16$, giving $e(\beta)\ge c=(11/20)/(64(1/3+7/16)^3)$. A full stage has harmonic measure tending to $\log 4$, with relative density $d\beta/(1/3+\beta)$. The integral of $(11/20)\max(1/64,\beta^5)/(1/3+\beta)^4$ over $[0,1]$ exceeds $119/1000$: use a left-end numerator and a right-end denominator on each of 256 equal intervals and sum the resulting rationals. Since $\log4<139/100$, the harmonic average of $e$ exceeds $119/1390$. Uniform passage along stages follows by compactness of $\beta\in[0,1]$ and the continuous bound on each subsequential limit. Any partially included initial or final stage has bounded harmonic measure, so the moving-average conclusion follows over intervals of diverging logarithmic length.

Using concavity of $p$ once more, the exact positive margins for the uniform and harmonic assertions are respectively
$$
 G-p(6-c)-1/80=\frac{1378341253620341009}{4593641483548868750000},
 \qquad
 G-p(6-119/1390)-7/90=\frac{28063755025430651}{18907924066642968750}.
$$
These are independently reproducible integer comparisons. The construction is a counterexample to excluding persistent feedback using ordinary B₃ alone. Its unbounded cubic price is essential to that interpretation.
