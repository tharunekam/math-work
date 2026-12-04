# A logarithmic bound for independent Fourier biases in a finite B₃ prefix

Let \(P\subseteq[0,N]\cap\mathbb Z\) have \(m>0\) elements and unique unordered triple sums, including repetitions. Let \(p\) be its uniform probability measure projected to \(G=\mathbb Z/q\mathbb Z\). Given a character \(\chi\) of \(G\), put \(\widehat p(\chi)=\sum_x p(x)\chi(x)\). Call a finite family \(\Lambda\) dissociated if \(\prod_{\chi\in\Lambda}\chi^{s_\chi}\) is nontrivial whenever some \(s_\chi\) is nonzero and all \(s_\chi\in\{-1,0,1\}\). Then
\[
 \sum_{\chi\in\Lambda}|\widehat p(\chi)|^6
 \le 4\log\!\left(\frac{6(3N+q)}{m^3}\right).
\tag{1}
\]
The logarithm can equivalently use \(q\|p*p*p\|_\infty\), which can be smaller. This is a finite Fourier estimate of the type obtained by Riesz products. The proof below needs no inverse theorem or continuity argument.

Let \(u\) be Haar probability on \(G\) and \(\tau=p*p*p\). For every residue, at most \(3N/q+1\) possible integer sums of elements of \(P\) lie in that class, and each has at most six ordered three-term representations. Hence \(\tau\le C u\) pointwise for \(C=6(3N+q)/m^3\). Write \(a_\chi=|\widehat p(\chi)|^3=|\widehat\tau(\chi)|\) and choose a rotation of \(\chi\) whose real part \(X_\chi\) has \(\tau\)-mean \(a_\chi\). If the Fourier coefficient is zero, use any rotation. For
\[
 T(x)=\prod_{\chi\in\Lambda}\bigl(1+\tfrac12a_\chi X_\chi(x)\bigr)
\]
all factors lie in \([1/2,3/2]\). Dissociation implies \(\mathbb E_u T=1\): every term in its character expansion other than the constant chosen from every factor integrates to zero. Thus \(\mathbb E_\tau T\le C\). The inequality \(\log(1+y)\ge y-y^2\) for \(|y|\le1/2\) yields
\[
 \sum_\chi a_\chi^2/4
 \le \mathbb E_\tau \log T
 \le \log \mathbb E_\tau T
 \le \log C,
\]
which proves (1).

### A quantitative consequence for biased digit blocks

Fix a base \(b\ge2\), a block length \(s\ge1\), and \(\delta>0\). Suppose that for \(k\) different \(j\ge0\) with \(b^{j+s}\le N\), some block at positions \(j,\ldots,j+s-1\) occurs in \(P\) with frequency differing from \(b^{-s}\) by at least \(\delta\). Then for constants depending only on \(b,s,\delta\),
\[
 |P|\le C_{b,s,\delta}\,N^{1/3}e^{-c_{b,s,\delta}k}.
\]
Different positions can have different overrepresented or underrepresented blocks. No digit needs to be completely absent.

Take \(q\) to be the largest power of \(b\) at most \(N\). Each discrepant block is an interval of length \(b^{-s}\) for the fractional part of \(a/b^{j+s}\). There exist \(H\ge1\) and \(\eta>0\), depending only on \(b,s,\delta\), so the discrepancy gives some \(1\le h_j\le H\) with \(|\mathbb E_{a\in P}e^{2\pi i h_ja/b^{j+s}}|\ge\eta\). Otherwise measures on the circle with this discrepancy and all fixed nonzero Fourier coefficients tending to zero would converge weakly to Lebesgue measure. There are finitely many digit intervals; each has boundary of Lebesgue measure zero, which gives the contradiction.

Choose \(D\) with \(b^D>H\), discard positions with \(j+s<D\), and take the most numerous congruence class of the remaining positions modulo \(D\). This gives at least \((k-D)/D\) characters. They are dissociated: if a signed sum of their frequencies were an integer, multiply by the largest denominator with a nonzero sign and reduce modulo \(b^D\). Every term except the corresponding \(\pm h_j\) disappears, which is impossible. As \(q\le N\), (1) gives \(\eta^6(k-D)/D\le4\log(24N/m^3)\). Rearrangement proves the bound, for example with \(c_{b,s,\delta}=\eta^6/(12D)\) and \(C_{b,s,\delta}=24^{1/3}e^{\eta^6/12}\).

Consequently, for an infinite B₃ set with positive upper critical density and any fixed discrepancy threshold, dense prefixes have a uniformly bounded number of biased digit-block positions, including widely separated positions. A general prefix can store information in correlations invisible to all of these individual tests. No unbounded family of strong Fourier biases has been deduced here for an unrestricted putative counterexample.
