# What true modulus activation permits in a fresh prime block

Let \(G=\prod_p\mathbb Z_p\) have Haar probability \(\mu\). A singleton progression of modulus \(q\) gives a cylinder \(\{x:x\equiv c_q\bmod q\}\). Its translate is again such a cylinder. At an integer \(n\le X\), the delayed model only activates moduli \(q\le n\). The union of the activated cylinders is therefore among the unions considered below. Write \(P=\{p_1<\cdots<p_k\}\), with \(Q=p_1\ge3\). An outside event \(W\) depends only on coordinates at primes outside \(P\).

## Conditional union estimate

For each \(p\in P\), split the first digits into lower and upper halves of sizes \((p-1)/2,(p+1)/2\), in either order. Let \(A\) be the event that all the block digits belong to their respective lower halves or all belong to their respective upper halves, and let \(\rho=\mu(\,\cdot\,|A)\). Put
\[
 a=(1+1/Q)/2,\qquad b=(1-1/Q)/2.
\]
If \(V\) is any union of cylinders, with each defining modulus divisible by at most \(r\) distinct primes of \(P\), then
\[
 \rho(V\cap W)\le b^{-r}\mu(V\cap W),\qquad \mu(A)\le 2a^k. \tag{1}
\]
The number of cylinders and their overlaps do not enter this bound.

To prove (1), sample the common side with its correct conditional probability. Given the side, the coordinates in \(P\) are independent, each with full \(p\)-adic law \(\pi_p\) given by Haar conditioned on its side. Outside coordinates retain their independent Haar distribution. Write \(\lambda_p\) for full Haar on \(\mathbb Z_p\). Since \(\pi_p\le b^{-1}\lambda_p\), one can retain the sampled coordinate with probability \(b\) and otherwise replace it by an independent draw from \((\lambda_p-b\pi_p)/(1-b)\). Make these retention choices independently over \(p\) and independently of the source conditional on the side. Leave all outside coordinates unchanged. The destination has law \(\mu\) for either side. On each source hit in \(V\cap W\), select one witnessing cylinder before the retention choices. For a countable union choose the first witness in a fixed enumeration. If all its touched coordinates are retained, the destination belongs to \(V\cap W\). This has conditional probability at least \(b^r\). Integrating proves the first inequality. Summing the two product probabilities gives the second. This argument uses the specified mixture of product laws, including their control on full prime-adic coordinates.

For \(q\le X\), the number of block primes dividing \(q\) is at most
\[
 R_P(X)=\max\{0\le j\le k:\ p_1\cdots p_j\le X\},
 \tag{2}
\]
with the empty product equal to 1 and \(X\ge1\). In particular \(r=1\) suffices below \(p_1p_2\) when \(k\ge2\), hence throughout \(X<Q^2\). This remains true for a modulus containing a power of one touched prime. Below \(Q^2\), even the square of a block prime cannot appear.

Suppose \(\mu(W)>0\) and a proposed union satisfies both an absolute mass budget \(\mu(V\mid W)\le K\mu(A)\) and weighted coverage \(\mu(V\mid A\cap W)\ge\alpha>0\). The event \(A\) is independent of \(W\). Applying (1) gives
\[
 \alpha\le 2K a^k b^{-r},\qquad
 r\ge\frac{k\log(1/a)-\log(2K/\alpha)}{\log(1/b)}. \tag{3}
\]
For \(k\le Q\) and fixed \(K,\alpha\), this requires \(r\ge k-O_{K,\alpha}(1)\), since both logarithms equal \(\log 2+O(1/Q)\). Thus at least one proposed modulus has size at least \(Q^{k-O_{K,\alpha}(1)}\). Coverage here is a fraction of the conditioned event. There is no assumption that any individual cylinder lies wholly in \(A\).

At the unary cutoff, a weaker assumption on the conditioned law also suffices. Suppose \(\sigma\) has the same outside distribution as \(\mu\) and, conditional on almost every outside configuration, each individual block coordinate has law at most \(C\lambda_p\). For \(V\) using at most one block prime per cylinder,
\[
 \sigma(V\cap W)\le \frac{C}{1-e^{-1}}\mu(V\cap W). \tag{4}
\]
Indeed an outside fiber is empty, full, or a union of one-coordinate tests \(x_p\in E_p\). Put \(u=\sum_p\lambda_p(E_p)\). The union bound gives \(\sigma(V\mid{\rm out})\le\min(1,Cu)\), while independence under Haar gives \(\mu(V\mid{\rm out})\ge 1-e^{-u}\ge(1-e^{-1})\min(1,u)\). Integrate over \(W\). The same proof only needs first-digit marginal bounds if \(X<Q^2\). Formula (4) makes no assertion about higher ranks under arbitrary conditional marginals.

## Actual integer counts

Let \(a_q\bmod q\) be arbitrary, with at most one selected class per modulus and with its first allowed hit at \(n\ge q\). For \(X\) a positive integer, the \(j\)-th positive allowed hit of a class of modulus \(q\) is at least \(jq\). Both its counting mass normalized by \(X\) and its harmonic mass normalized by \(H_X=\sum_{n\le X}1/n\) are consequently at most \(1/q\). The union of the allowed hits of all selected moduli touching \(P\) has each mass bounded by
\[
 \sum_{p\in P}\sum_{j\le X/p}\frac1{pj}
 =\sum_{p\in P}\frac{H_{\lfloor X/p\rfloor}}p. \tag{5}
\]
The same upper bound holds for any first-hit assignment to those moduli and on any subset of surviving integers. Relative normalization by survivor mass costs its reciprocal.

For example, fix \(0<\kappa<1/2\), \(C>0\), and \(P\subset[Q,Q+Q^{1-2\kappa}]\). If \(X\le Q^C\), (5) is \(O_C(Q^{-2\kappa}\log(2Q))\) by counting all integers in the interval and bounding \(1/p\le 1/Q\). This tends to zero even allowing every possible cofactor and every contributing residue. Thus singleton progressions involving a prime of this particular cluster cannot produce a macroscopic delayed trace on polynomial observation scales. Formula (3) bounds Haar-efficient approximation, while (5) separately bounds the integer trace without any Haar approximation hypothesis. Moduli disjoint from the block are outside the trace bound.
