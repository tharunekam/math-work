# A fixed improvement beyond twice the logarithmic Euler cutoff

Put \(L=\log(1/h)\), fix \(\kappa=2.0003\), and put \(P=\kappa L\). For every \(x\in(0,1]\) and fixed bounded interval \(I\), the number of squarefree integers supported on primes at most \(P\) for which \(\varphi(m)/m\in x+hI\) is \(O(1)\) as \(h\downarrow0\). The bound is uniform for \(x\) in a compact subset of \((0,1]\) and \(I\) in a fixed bounded interval. It also holds for every smaller cutoff, by inclusion. At an unattained rational, and also at any rational if the exact centre is excluded, these signed prefix windows have probability \(o(h)\). At every centre every locally finite rescaled prefix tangent has boundedly many atoms throughout this cutoff range. The improvement over the binary Plotkin threshold comes from common divisors of the predecessor products of differing primes.

**A uniform sieve for predecessors.** Write \(N=\pi(P)\), \(\delta=e^{-4}/13\), and let \(\mathcal L\) be the primes between \(P^\delta\) and \(P^{1/13}\). Mertens' theorem gives \(\sum_{\ell\in\mathcal L}1/(\ell-1)=4+o(1)\). If \(\mathcal J\subset\mathcal L\) has reciprocal sum at least \(2-o(1)\), choose a subfamily of sum \(2+o(1)\), possible since every individual summand tends uniformly to zero. Then
\[
 \#\{p\le P:\ p\ {\rm prime},\ \ell\nmid p-1\ \text{for every }\ell\in\mathcal J\}
 \ \le (7/45+o(1))N. \tag{1}
\]
Indeed, the degree-six upper Bonferroni inequality, applied to the chosen subfamily and divided by \(N\), gives \(\sum_{j=0}^6(-1)^j e_j+o(1)\), with \(e_j\) the elementary symmetric sum of the reciprocal weights. All moduli are products of at most six distinct primes, hence \(\le P^{6/13}\). Bombieri–Vinogradov bounds the total absolute error of the prime counts in the residue class 1 by \(o(N)\), uniformly in the subfamily, since each squarefree modulus occurs only once. Here one can use the version with main term \(\operatorname{li}(P)/\varphi(d)\), and then \(\operatorname{li}(P)/N\to1\). As \(\sum w_\ell^2=o(1)\), \(e_j=2^j/j!+o(1)\) uniformly at these bounded orders. The alternating sum is \(7/45\). A convenient reference for the prime-count form of [Bombieri–Vinogradov is Fouvry and Iwaniec, introduction](https://people.math.ethz.ch/~kowalski/fouvry-iwaniec-on-a-theorem.pdf).

**Pairwise arithmetic.** Identify a hit with its prime set \(S\). For two distinct hits \(S,T\), let \(A=S\setminus T,\ B=T\setminus S\), and
\[
 w=\sum_{p\in A\cup B}\log p,\qquad
 g=\gcd\left(\prod_{p\in A}(p-1),\prod_{p\in B}(p-1)\right).
\]
After cancellation of common bits the quotient of Euler ratios differs from 1 by \(O_{x,I}(h)\). It is unequal to 1, by inspecting the largest prime in \(A\cup B\). Its reduced denominator is at most \(\exp(w)/g\): the cross-products on the two sides contain the two predecessor products respectively. Hence
\[
 w\ge L+\log g-O_{x,I}(1). \tag{2}
\]

Partition the hits into a fixed number of classes by cardinality, using bins of width \(0.01N\). For two distinct hits from a single class we have \(||A|-|B||\le0.01N+1\). On the other hand \(|A|+|B|\ge(L-O(1))/\log P=(1/\kappa+o(1))N\) by (2) and the PNT. Thus \(\min(|A|,|B|)>0.24N\) for all sufficiently large \(P\).

For each \(\ell\in\mathcal L\) write \(A_\ell=\#\{p\in A:\ell\mid p-1\}\), and define \(B_\ell\) analogously. For any partition \(\mathcal J,\mathcal J^c\) of \(\mathcal L\), at least one part has reciprocal sum \(2-o(1)\) or larger. If it is the first part, (1) shows that at least \((0.24-7/45-o(1))N\) members of \(A\) have a divisor of \(p-1\) in \(\mathcal J\). If it is the second part the corresponding assertion holds for \(B\) and \(\mathcal J^c\). Therefore
\[
 \sum_{\ell\in\mathcal L}\min(A_\ell,B_\ell)
 =\min_{\mathcal J\subseteq\mathcal L}
   \left(\sum_{\ell\in\mathcal J} A_\ell+
         \sum_{\ell\notin\mathcal J} B_\ell\right)
 \ge 0.08N.
\]
Each \(\ell^{\min(A_\ell,B_\ell)}\) divides \(g\), and the \(\ell\)'s are distinct. Consequently \(\log g\ge0.08\delta N\log P>0.00011 P\) for large \(P\). Combining with (2), the weighted Hamming distance within a single class is at least \(D=L+0.00011P-O(1)\).

**Counting.** For \(M\) words in that class, the sum of their ordered pair distances is at least \(M(M-1)D\). The exact contribution of a prime present in \(z\) words is \(2z(M-z)\log p\le M^2\log p/2\). Thus
\[
 M(M-1)D\le \tfrac12M^2\vartheta(P).
\]
Since \(\vartheta(P)=(1+o(1))P\) and \(1/\kappa+0.00011>1/2\), this uniformly bounds \(M\) and hence the full number of hits. At \(x=0\) there are eventually none, since the smallest Euler ratio through \(P\) is \(\gg1/\log P\).

At rational \(x=a/b\), any hit unequal to \(x\) has \(m\gg H=1/h\) by the nonzero integer \(b\varphi(m)-am\). Its individual Bernoulli prefix mass is \(\prod_{p\le P'}(1-1/p)/\varphi(m)\ll h/\log(2P')\) for its actual cutoff \(P'\le P\). A nonempty window forces \(P'\gg L\) since \(m\le\exp(\vartheta(P'))\), so the bounded number of hits yields \(o(h)\). The finite-atom tangent conclusion follows by testing disjoint neighborhoods of putative support points. The constant \(\kappa\) is a convenient verified choice, with no optimality asserted. This remains a logarithmic cutoff.
