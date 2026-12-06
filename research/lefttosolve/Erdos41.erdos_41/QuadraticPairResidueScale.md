# Pair labels modulo every modulus at the quadratic rank scale

Let \(A\) be an \(n\)-site integer \(B_3\) set in an interval of diameter \(X\). Write \(U=A+A\) with unrestricted unordered pairs, hence \(K=|U|=n(n+1)/2\). For every positive integer \(M\),
\[
 |U\bmod M| \ \ge\ \frac{K^2}{K+2n\lfloor2X/M\rfloor}.
\]
In fact if \(r_v\) counts distinct physical pair labels in residue \(v\bmod M\), then
\[
 \sum_v r_v(r_v-1)\le 2n\lfloor2X/M\rfloor .
\]
When \(X\le Dn^3\) this gives \(|U\bmod M|\gg_D\min(M,n^2)\) simultaneously for every \(M\). At \(M/n^2\to\infty\), all but \(o(n^2)\) physical pair labels lie in singleton residue fibres, uniformly over such prefixes. At \(M\asymp n^2\) a positive fraction of the quadratic number of potential residue labels is already attained. For the vertex law itself, the ordinary quartic residue Fourier bound below stays uniform up to order \(n^2\); the shared-vertex error in *ResidueGrowth.md* grows at order \(M/n\).

## Nonzero shift capacity

For \(d\ne0\) there are at most \(n\) unordered pair-label records \(a+b-c-e=d\). If \(d=x-y\) for vertices, \(B_2\) fixes \(x,y\). By \(B_3\), the records are exactly \((\{x,z\},\{y,z\})\) for \(z\in A\). Otherwise the two sides of any record have disjoint vertex support. Fixing a site \(a\) on the positive side determines the remaining positive site \(b\) and the unordered negative pair. Indeed two records with fixed \(a\) give \(b+c'+e'=b'+c+e\), and \(b\) differs from both \(c,e\). The equal multisets force \(b=b'\) and then \(\{c,e\}=\{c',e'\}\). Thus the positive supports of distinct records are disjoint. The symmetric statement holds for the negative supports. This is the uncoloured unordered form of the shift decoder in *PairSumShiftGap.md* and the ordered formula in *FiniteEndpointTripleSmoothing.md*.

Equal residues of distinct pair labels differ by one of the \(2\lfloor2X/M\rfloor\) nonzero multiples of \(M\) in their possible range. The shift bound gives the stated second factorial moment. Applying Cauchy gives the support bound. For \(A\) equipped with uniform probability and \(\phi(\theta)=n^{-1}\sum_{a\in A}\exp(2\pi ia\theta)\), the ordered zero-displacement count is \(2n^2-n\). Every nonzero unordered record has at most four orderings. Orthogonality therefore gives
\[
 \sum_{t=0}^{M-1}|\phi(t/M)|^4
 \ \le\ \frac{M}{n^4}\bigl(2n^2-n+8n\lfloor2X/M\rfloor\bigr)
 \ \le\ \frac{2M}{n^2}+\frac{16X}{n^3}.
\]
This form covers moving moduli without taking compatible fixed-modulus limits.

## An actual modular Sidon subset

Put \(J=\lfloor 2X/M\rfloor\). There is a subset \(B\subset A\) whose projection to \(\mathbb Z/M\) is injective and Sidon (allowing repeated summands) of size at least
\[
       c\,\frac{n^2}{n+2J}\,
            \frac{\exp(-C\sqrt{\log(2M)})}{(1+J)^{1/3}}
\]
with absolute positive constants. This is an auxiliary finite extraction, using only ordinary integer \(B_3\).

Join two different vertices whose difference is divisible by \(M/\gcd(M,2)\). The graph has at most \(J\) edges because positive vertex differences are unique. A random vertex order, keeping vertices earlier than all their neighbours, gives an independent set of size at least \(\sum 1/(1+\deg a)\ge n^2/(n+2J)\). In the surviving set, vertices are distinct modulo \(M\) and their doubles are distinct as well.

The cyclic group contains a set of at least \(cM\exp(-C\sqrt{\log(2M)})\) residues with no nonconstant progression \(x+z=2y\). For completeness let \(d\) be of order \(\sqrt{\log M}\), set \(b=\lfloor(M/3)^{1/d}\rfloor\), and use \(d\)-digit base-\(b\) integers with digits from 0 through \(\lfloor(b-1)/2\rfloor\). A most frequent value of the sum of squared digits retains at least \((b/2)^d/(db^2+1)\) choices. Their integer representatives lie below \(M/3\); sums do not wrap modulo \(M\) or carry between base positions. Equal endpoint and midpoint digit norms, together with coordinatewise averaging, imply equality of all three digit vectors. The elementary bound on the size follows from the choices of \(b,d\); adjust \(c,C\) for bounded \(M\). Some translate retains at least that proportion of the independent vertex set.

For the surviving vertices, a modular equal-pair collision involving at most three distinct vertices is impossible. Shared vertices cancel by modular injectivity, two doubled vertices are excluded, and a single doubled side is excluded by the progression condition. All remaining bad configurations use four distinct vertices. At each nonzero positive displacement \(jM\) with \(j\le J\), a fixed vertex occurs in at most one positive pair and one negative pair in the list of bad configurations. Indeed \(jM\) cannot be a vertex difference of the surviving row. Its maximum degree across all \(j\) is at most \(2J\). If \(n'\) vertices have survived so far there are at most \(Jn'/2\) four-element bad sets. Keep vertices independently with probability \(p=(1+J)^{-1/3}\). The expected number retained minus the number of surviving bad sets is at least \(p n'-p^4 Jn'/2\ge pn'/2\). Delete a vertex from each remaining bad set. The resulting row has the claimed modular Sidon property.

In a cubic-span prefix, at a modulus of order \(n^{2+\epsilon}\) for \(0\le\epsilon\le1\), this gives \(n^{(2+\epsilon)/3-o(1)}\) actual vertices with pair uniqueness modulo that modulus. At moduli exceeding \(2X\) the full row already has this property. The pair and residue conclusions do not impose any modular hypothesis on the original integer \(B_3\) set.
