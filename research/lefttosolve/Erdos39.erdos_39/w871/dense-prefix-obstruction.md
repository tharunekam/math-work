# Dense finite Sidon rulers can force sparse later intervals

Let \(A\) be an integer Sidon set with \(s\) marks contained in \(M\) consecutive integers. Put \(\Delta=(\sqrt M-s)_+\). For every integer Sidon superset \(S\), every interval \(I\) of diameter \(X\), and every integer \(h\ge1\),
\[
 |S\cap I|\le 2s+\frac{X}{h+1}
       +2h\left(1-\frac{s^2}{M+2h-1}\right)
 \le 2s+\frac{X}{h+1}+\frac{4h^2}{M}
       +\frac{4h\Delta}{\sqrt M}.
 \tag{1}
\]
The positions of the new marks are unrestricted. In particular, if \(s\ge\sqrt M-O(M^{1/4})\), every interval of diameter \(\lfloor M^{5/4}\rfloor\) in every extension contains only \(O(\sqrt M)\) marks.

## Kernel-verified finite and infinite bounds

For every integer \(t\ge2\), suppose a Sidon set has at least \(t^2-t\) different marks in some interval of \(t^4\) consecutive integers. Every interval of diameter \(t^5\) then contains at most \(11t^2\) of its marks. Both intervals may start anywhere in the nonnegative integers. The proof selects exactly \(s=t^2-t\) of the old marks and takes \(h=t^3\) in (1).

If these configurations occur at arbitrarily large \(t\), then arbitrarily large \(X=t^5\) satisfy \(A(X)^5\le 11^5X^2\), where \(A(X)\) counts all marks up to and including \(X\). More explicitly, for every integer \(C\ge1\) and cutoff \(T\), some \(X>T\) satisfies \(C A(X)^9<X^4\). This violates the registered lower bound at \(\epsilon=1/18\). The obstruction requires recurrent near-maximal configurations. The original problem permits thinner prefixes.

The Lean proof of the first inequality in (1) uses integer arithmetic and retains the floor in the term \(X/(h+1)\). The more general asymptotic consequences and the cyclic expectation calculation below are mathematical derivations. [Interval inequality](DensePrefixBound.lean) · [Power-scale and infinite corollaries](DensePrefixScales.lean) · [Window moments](DenseWindowMoments.lean) · [Adjacent-gap count](UnspentAdjacentGaps.lean)

## Proof

Write \(D_A\) for the positive differences of \(A\) and \(U_A(h)=|[1,h]\setminus D_A|\), counting integers. Sort only the genuinely new marks \((S\cap I)\setminus A\). Their adjacent gaps are distinct because \(S\) is Sidon. Each also differs from every positive gap of \(A\), since an equality would give a second representation with different endpoints. At most \(U_A(h)\) adjacent gaps are at most \(h\). The larger ones are at least \(h+1\), and all the adjacent gaps sum to at most \(X\). Hence
\[
 |(S\cap I)\setminus A|\le1+U_A(h)+X/(h+1).
 \tag{2}
\]

Translate the old interval to \([0,M)\). For \(r=2h\), let \(n_t=|A\cap[t,t+r)|\) where \(t=1-r,\ldots,M-1\). Every mark occurs \(r\) times and a pair at distance \(d<r\) occurs \(r-d\) times. Difference uniqueness and Cauchy–Schwarz give
\[
 2\sum_{\substack{d\in D_A\\d<r}}(r-d)
 =\sum_t n_t^2-rs
 \ge \frac{r^2s^2}{M+r-1}-rs.
\]
The total weight of all possible positive differences below \(r\) is \(r(r-1)/2\). Each absent \(d\le h\) has weight at least \(h\). Subtracting the used weight and dividing by \(h\) gives
\[
 U_A(h)\le s-1+2h\left(1-\frac{s^2}{M+2h-1}\right).
 \tag{3}
\]
Apply (2), count at most \(s\) old marks, and use \(M-s^2\le2\sqrt M\,\Delta\) to obtain (1).

## Consequences for all-scale constructions

If \(0<\gamma\le1/4\) and \(\Delta=O(M^{1/2-\gamma})\), take \(h=\lfloor M^{1/2+\gamma}\rfloor\) and \(X=\lfloor M^{1+\gamma}\rfloor\). The Sidon bound \(\binom{s}{2}\le M-1\) gives \(s=O(\sqrt M)\), and every term in (1) is \(O(\sqrt M)\). If an infinite Sidon set contains such configurations at unbounded \(M\), even at distant translations, its lower counting exponent is at most \(1/(2+2\gamma)\). For \(\gamma=1/4\) this is \(2/5\).

At \(X=\lfloor M^{3/2}\rfloor\), attaining \(|S\cap I|\ge cM^{3/4}\) for fixed \(c>0\) requires \(\Delta=\Omega_c(\sqrt M)\). Indeed take \(h=\lceil4M^{3/4}/c\rceil\). The large-gap term is at most \(cM^{3/4}/4\), and \(2s+4h^2/M=O_c(\sqrt M)\). More generally, if \(K=|S\cap I|\ge M^{3/4-o(1)}\), put \(h=\max(1,\lceil 2X/K\rceil)\). Then \(4h^2/M\le M^{1/2+o(1)}\) and (1) forces \(\Delta\ge M^{1/2-o(1)}\). For a template with \(\sqrt M-O(1)\) original marks, these are necessary lower bounds on the number of old marks that must be discarded before such an extension.

These estimates apply to each fixed prefix at its associated finite cutoff. Its extension may still satisfy an eventual lower bound. A guarantee uniform over arbitrary inherited near-extremal prefixes encounters the obstruction at arbitrarily large cutoffs. Constructing a coherent sequence of thinner prefixes with sufficiently many unused short differences remains open.

## A uniform constraint on every interval

Suppose disjoint finite lists of marks of one Sidon set lie in intervals of \(M\) and \(N\) integers and have sizes \(s,b\). The intervals themselves may overlap. With integer window width \(r\ge1\), put \(m=M+r-1\) and \(n=N+r-1\). Their exact joint bound is
\[
rn s^2+rm b^2\le mn(r-1+s+b).
\]
The positive distances within either list and those within the other list are all distinct. Their combined triangular weight is at most \(r(r-1)/2\). Apply the sliding-window first and second moments in each interval separately, add their Cauchy lower bounds, and use this one combined upper bound. Lean verifies the exact inequality for every positive even width, which includes the widths used below. [Two-interval theorem](SharedWindowBudget.lean) · [Axiom check](shared-window-kernel.json)

This gives an every-scale restriction on the shape of any candidate. Write \(K=|S\cap[1,X]|\), let \(s=|S\cap J|\) for an arbitrary interval \(J\) of \(M\) integers, and take the second list to be \((S\cap[1,X])\setminus J\). Its size \(b\) satisfies \(0\le K-b\le s\). Pair counting gives \(s\le2\sqrt M\) and \(K\le2\sqrt X\) for positive \(M,X\). The exact bound gives
\[
\frac{s^2}{M}+\frac{K^2}{X}\le
1+\frac{2\sqrt M+2\sqrt X}{r}
  +\frac{4(r-1)}{M}+\frac{4(r-1)}{X}
  +8\sqrt{M/X}.
\]
The two denominator corrections use \(s^2\le4M\) and \(b^2\le4X\). The last term bounds \((K^2-b^2)/X\le 2sK/X\). For \(X=\lfloor M^{4/3}\rfloor\) and \(r=2\lceil M^{5/6}/2\rceil\), the total error is \(O(M^{-1/6})\), uniformly in the location of \(J\). Consequently an eventual bound \(K\ge\sqrt X/L(X)\) with \(L(X)=X^{o(1)}\) forces
\[
\sqrt M-|S\cap J|\ \ge\ (1/2-o(1))\frac{\sqrt M}{L(X)^2}
\]
in every sufficiently large interval size \(M\). Indeed the error is \(o(L(X)^{-2})\) and \(1-\sqrt{1-u}\ge u/2\) for \(0\le u\le1\). These necessary conditions permit an all-scale exponent of \(1/2\) with suitably thin local configurations.

The same counting argument can charge several disjoint intervals at once. For \(A(x)=|S\cap[1,x]|\), set \(a=\lceil(5/4)\log_2 M\rceil\), \(b=\lfloor(3/2)\log_2 M\rfloor\), and \(c=2(1-2^{-1/2})^2\). The resulting estimate is
\[
\frac{|S\cap J|^2}{M}+c\sum_{j=a}^b \frac{A(2^j)^2}{2^j}\le1+O(M^{-1/16}).
\]
For the derivation take \(i_0=\lceil(9/8)\log_2 M\rceil\). Along with the old marks in \(J\), use the genuinely new marks in each shell \((2^{i-1},2^i]\) for \(i_0<i\le b\), with counts \(b_i\). The shell lengths are \(2^{i-1}\). Use a common even window width \(r=2\lceil M^{7/8}/2\rceil\). All internal pair distances remain distinct across these lists. The summed diagonal divided by \(r\) is \(O(M^{-1/8})\) because all the shell marks together number at most \(2\sqrt{2^b}\). Replacing the enlarged interval denominators by the actual interval lengths costs \(O(r/M+r/2^{i_0})\) by pair counting and a geometric series. Thus
\[
 |S\cap J|^2/M+2\sum_{i=i_0+1}^{b} b_i^2/2^i\le 1+O(M^{-1/8}).
\]
Write \(x_i=b_i/2^{i/2}\) on the indicated shells and zero elsewhere. For \(a\le j\le b\), the sum \(y_j=\sum_{i\le j}2^{-(j-i)/2}x_i\) differs from \(A(2^j)/2^{j/2}\) by at most \((A(2^{i_0})+s)2^{-j/2}\). These errors sum to \(O(M^{-1/16})\), and both normalized counts are bounded by 2. Cauchy–Schwarz with geometric weights, summed in \(j\), gives \(\sum_j y_j^2\le(1-2^{-1/2})^{-2}\sum_i x_i^2\). This proves the stated bound. It constrains every translated interval using a sum of densities at different cutoffs.

## A sharper constant for one cut of Ruzsa’s cyclic ruler

For a prime \(q\) and primitive root \(r\bmod q\), put \(M=q(q-1)\). In Chinese remainder coordinates modulo \(q-1\) and \(q\), take \((i,r^i)\) for \(i\in\mathbb Z/(q-1)\mathbb Z\). A difference between distinct marks has two nonzero coordinates. For each nonzero coordinate pair \((a,b)\), the difference from rank \(j\) to rank \(j+a\) has second coordinate \(r^j(r^a-1)\). There is a unique \(j\) making it equal to \(b\). Thus \(s=q-1=(1+o(1))\sqrt M\), and the unrepresented nonzero residues are precisely the multiples of \(q\) or \(q-1\). Every cut gives an ordinary Sidon set subject to (1). [Martin and O’Bryant, *Constructions of Generalized Sidon Sets*](https://www.math.ubc.ca/~gerg/papers/downloads/CGSS.pdf)

Choose a cut uniformly and lift the points to \([0,M)\). For any represented \(1\le d\le h<M\), its ordered pair crosses the cut with probability \(d/M\). Consequently some cut satisfies
\[
 U_A(h)\le\left\lfloor h/q\right\rfloor+\left\lfloor h/(q-1)\right\rfloor+
           \frac{h(h+1)}{2M}.
\]
For this cut, \(h=\lfloor M^{3/4}\rfloor\) and \(X=\lfloor M^{5/4}\rfloor\), equation (2) bounds the genuinely new marks by \((3/2+o(1))\sqrt M\), and the total by \((5/2+o(1))\sqrt M\).
