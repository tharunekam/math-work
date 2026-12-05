# Independent review of the growing-defect sieve

Reviewed the manuscript with SHA-256 de0af04cd21e24466651c0c814c6a8c9ea28dce50f492f40cbd64e23c0b36741. Its bound is uniform for $0\le R\le\log X$.

For a shift $a=1-3j$ in this range, $K-a$ is positive on $(X,2X]$ for large $X$. Removing the full square part supported on inert primes gives $K-a=d^2v$, where $v$ has no inert prime divisor. Counting extra possibilities for $d$ only increases the bound. The contribution from $d>(\log X)^3$ is uniformly $O(X/(\log X)^3+\sqrt X)$, including the floor errors.

For $d$ in the small range, the primitive residue conditions on $v$ are distinct for every retained prime $p\nmid ad$. With $Q=L^{1/2}$ and $z=L^{1/20}$, the expected $\log b$ under the normalized sieve product is at most $(2+o(1))\log z<(\log Q)/2$, uniformly in $a,d$. Markov therefore retains at least half of the product in the large-sieve denominator. The omitted prime correction factors are bounded by $F(|a|)F(d)$. The reciprocal-prime contribution from inert primes supplies the additional half power of $\log X$. The excluded-residue-class form used here is given in [Yamada, Lemma 1](https://math.colgate.edu/~integers/u91/u91.pdf).

The $F(d)/d^2$ sum converges, and the divisor expansion of $F(|1-3j|)$ has bounded mean over $|j|\le R$. In the latter argument the harmless $+1$ in an interval count modulo $b$ is absorbed by $O((R+1)/b)$ because $b\le 3R+1$. These two estimates justify taking the union over changing shifts. The dyadic density conclusion follows for nonmonotone $f=o(\sqrt{\log})$ by taking the maximum of $f(K)$ over primes in each finite dyadic interval, then summing the uniform bounds. No change to the main analytic estimate is needed.
