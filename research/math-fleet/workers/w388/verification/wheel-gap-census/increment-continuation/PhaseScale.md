# The scale of the phase-sensitive two-flank guarantee

Let \(k=m+1\), let \(Q=\prod_{p\le 2k}p\), and put \(\theta=\varphi(Q)/Q\). For even \(d\), use the two-flank quantity \(C_m(d)\) from [TwoFlankTransfer.md](TwoFlankTransfer.md). For an allowed translate \(c\), write \(F_k(c,d)=\max_i(\ell_i+r_{k+1-i})\). Uniformly in every even separation, as \(k\to\infty\),
\[
 H(k)\ \le\ C_m(d)\ \le\ \frac{k+O(\sqrt{k}\log^2 k)}{\theta}
       = (e^\gamma+o(1))k\log k .
\]
Here \(H(k)\) is the minimum admissible diameter. Its classical lower estimate \(H(k)\ge(\tfrac12-o(1))k\log k\) shows that every phase has the same order \(k\log k\). The bound concerns a universally guaranteed extension from a retained optimum using its separation and single-site fresh assignments. Actual growth \(Y(z)-Y(x)\) can exceed it.

## Why two prescribed endpoints cost only two logarithms in probability

Choose \(c\) uniformly modulo \(Q\). The probability \(D_d\) that \(c,c+d\) are both units is \(\prod_{p\mid Q}(1-\nu_p/p)\), where \(\nu_p=1\) when \(p\mid d\) and \(\nu_p=2\) otherwise. Since \(d\) is even,
\[
 D_d/\theta^2\ \ge\ 2\prod_{p>2}\left(1-\frac{1}{(p-1)^2}\right)>0 .
\]
All bounds below are therefore uniform in the residue of \(d\).

For \(A\) uniformly translated modulo any squarefree \(Q\), let \(X_h(A)\) count the units in \(A+1,\dots,A+h\). The classical reduced-residue variance bound is \(\operatorname{Var}X_h\le h\theta\). Here is a direct proof. For an offset \(t\), the joint unit probability is \(\prod_{p\mid Q}(1-2/p+\mathbf1_{p\mid t}/p)=\sum_{s\mid Q}a_s\mathbf1_{s\mid t}\), with
\[
 a_s=\prod_{p\mid s}p^{-1}\prod_{p\mid Q,\ p\nmid s}(1-2/p)\ge0 .
\]
Counting pairs in \([1,h]\) congruent modulo \(s\) gives \(h^2/s+s\{h/s\}(1-\{h/s\})\). The two Euler products give \(\sum a_s/s=\theta^2\) and \(\sum a_s=\theta\). Inserting the count into the second moment and using \(s\{h/s\}\le h\) proves the bound. This identity is the classical Hausman–Shapiro variance calculation. The bound also appears in Montgomery–Vaughan and in Gorodetsky's review of the primorial case. [Montgomery–Vaughan, Annals of Mathematics (1986)](https://doi.org/10.2307/1971274) · [Gorodetsky, §1.6.1](https://doi.org/10.1007/s00209-024-03601-w)

## One translate controls every left and right quantile

Let \(M=2^J\) be the smallest power of two at least \(2k/\theta\). For each side let \(E^\pm(c)\) be the maximum over \(0\le h\le M\) of the absolute discrepancy of the \(h\) sites beginning at its endpoint and proceeding outwards. For either side the random start is uniform before conditioning. Every prefix of length \(h\) is the disjoint union of at most \(J+1\) intervals of the dyadic partition of \([1,M]\). Cauchy–Schwarz gives \(E^\pm(c)^2\) at most \(J+1\) times the sum of squared discrepancies over every interval at every level. Each level contributes at most \(M\theta\) in expectation by the variance bound, including intervals in the reflected left flank. Thus
\[
 \mathbb E((E^-)^2+(E^+)^2)\le2(J+1)^2M\theta.
\]
There is an allowed \(c\) on which both discrepancies are at most \(t=(J+1)\sqrt{2M\theta/D_d}\). Here \(t=O(\sqrt k\log^2 k)=o(k)\) by Mertens' product formula. For each \(1\le i\le k\), the first \(\lceil(i+t)/\theta\rceil\) sites on each flank contain at least \(i\) units. These lengths are at most \(M\) for large \(k\). The last included site has distance one less than its interval length, so \(\ell_i,r_i\le(i+t)/\theta\). Consequently \(F_k(c,d)\le(k+1+2t)/\theta\), as claimed. The two extreme splits give \(C_m(d)\ge H(k)\) since the first \(k\) units of each arm form an admissible \(k\)-tuple.

There is a distribution statement for the finite wheel alone. For every \(\epsilon>0\), all but \(O(\log^4 k/(k\epsilon^2))\) of the allowed translates have both discrepancies at most \(\epsilon k\), uniformly in \(d\). This follows by Markov's inequality conditioned on the two endpoints. On these translates \(F_k(c,d)=(1+O(\epsilon)+O(1/k))k/\theta\) for fixed \(0<\epsilon<1/4\); for the lower bound use the upper count in a prefix ending at the \(k\)-th unit. Actual globally maximizing Jacobsthal gaps can sample these translates nonuniformly.

## Prior mathematical and computational work

François Brunel already formalized the universal one-sided admissible-diameter transfer in **Extension687**. His manuscript, lines 8073–8100 at the cited commit, already splits both flanks of a specific fixed length-5261 cover, tests prime-labelled cross-pairs, and computes exact singleton-only and unrestricted extensions by 16 and 50 primes. Our minimization retains only the separation modulo the small wheel. It loses the measured prefix and cross-pair information in his computation. The finite phase calculation and the variance estimate above constitute independent derivations. No priority claim is made. [Brunel, Extension687](https://github.com/francoisbrunel/open-math-agents/blob/12a9f5d8f7fd3a39b7e3fafe4c5c168491243bb2/research/erdos687/Extension687.lean) · [Brunel, matched extensions](https://github.com/francoisbrunel/open-math-agents/blob/12a9f5d8f7fd3a39b7e3fafe4c5c168491243bb2/research/erdos687/couverture_par_echelles_687.tex#L8073-L8100)

Hagedorn used residue coverings to compute maximal primorial gaps. Holt and Rudd gave recursions for adjoining new primes to cycles of gaps. Ziller and Morack studied primorials with paired progressions, and Ziller studied which even differences occur between consecutive units. These are precedents for using a wheel, endpoint pairs, and gap neighbors. [Hagedorn](https://hagedorn.pages.tcnj.edu/files/2022/08/Jacobsthal.pdf) · [Holt–Rudd](https://arxiv.org/abs/1408.6002) · [Ziller–Morack](https://arxiv.org/abs/1706.00317) · [Ziller](https://arxiv.org/abs/2007.01808)

The local sharpness construction in the preceding note supplies prescribed long old intervals achieving \(C_m(d)\). Together these results put a quantitative ceiling on that preservation argument. A matching upper bound on the true \(Y\) would require information about global optimizers or other covering profiles. This paper argument has no Lean acceptance attached to it.
