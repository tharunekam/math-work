# Mixed exponents in the primitive class 7 modulo 8

This note analyzes the class already isolated in desk note 517470. It proves an average formula and bounds how many exponent pairs a prime can eliminate. The universal four-square assertion remains open.

## What transfers from Crocker's argument

For each fixed base \(k\ge2\), Crocker proved that infinitely many integers fail to be a sum of two squares and at most two powers of \(k\). For base two he constructs a finite covering certificate for a particular integer below \(2^{1417}\). Modulo 32 the main unresolved cases fix one exponent to 1 or 3, leaving a single exponent to cover. His first 139 congruences treat these one-dimensional cases and additional congruences handle the special cases. His proof then uses a scaling lemma. In Sun's problem both restricted roots may have odd prime divisors. Reduction modulo 8 gives three families on \(n\equiv7\bmod8\), each still depending on both exponents \(b,d\). [Crocker, 2008, Theorem 1 and pp. 238–240](https://www.impan.pl/shop/en/publication/transaction/download/product/87281)

Write the three offsets as \(u9^b+v25^d\), where \((u,v)\) ranges over \((1,1),(4,1),(1,4)\). Fix a prime \(p\equiv3\bmod4\) different from 3. Let \(h=\operatorname{ord}_p(9)\), \(k=\operatorname{ord}_p(25)\). Both are odd. The map \(b\mapsto 9^b\) is one-to-one on a period, as is \(d\mapsto25^d\). For each \(b\) there is at most one compatible \(d\bmod k\) with \(u9^b+v25^d=n\bmod p\), and conversely. Each fixed prime and target residue can therefore hit at most \(\min(h,k)\) cells of the \(h\times k\) period of any one family. In the finite rectangle \(0\le b<B,\ 0\le d<D\), an elementary maximum is

\[
\min\{B\lceil D/k\rceil,\ D\lceil B/h\rceil\}.
\]

Only a subset of the cells hit modulo \(p\) has odd \(p\)-adic valuation. If \(p\mid n\), the hit count is zero, since \(-1\) is a nonsquare and both offset terms are nonzero squares.

When \(9,25\) both generate the full quadratic-residue subgroup of \(\mathbb F_p^\times\), the exact full-period count for \(p\nmid n\) is

\[
\frac{p-1-2\chi(n)}4,\qquad
\text{fraction } \frac{p-1-2\chi(n)}{(p-1)^2},
\]

where \(\chi\) is the quadratic character. Indeed, expand \((1+\chi(t))(1+\chi(n-t))/4\) over \(t\ne0,n\). The two individual character sums are each \(-\chi(n)\). The product sum is 1, since \(\sum_t\chi(t(t-n))=-1\) and \(\chi(-1)=-1\). The first identity also follows by counting \(y^2=t(t-n)\) through \((2t-n-2y)(2t-n+2y)=n^2\), which has \(p-1\) ordered factorizations over \(\mathbb F_p^\times\). The factors \(u,v\) are squares, so they permute the two full subgroups.

## An unconditional first-moment formula

Let \(R(n)\) count ordered sextuples of nonnegative integers \((a,b,c,d,x,y)\) in the registered identity. Then

\[
\sum_{\substack{n\le X\\n\equiv7\bmod8}} R(n)
=\frac{3\pi}{16\log 9\log25}X(\log X)^2+O(X\log X).
\]

For each of the three choices of \(u,v\), write \(s=u9^b+v25^d\). For the \((1,1)\) family we require \(x^2+y^2\equiv5\bmod8\). The other two families require \(x^2+y^2\equiv2\bmod8\). In either case 16 of the 64 residue classes of ordered pairs \((x,y)\bmod8\) qualify. The nonnegative quadrant of the disk \(x^2+y^2\le T\) contains \(\pi T/16+O(\sqrt T+1)\) lattice points in their union. To see the error bound, tile the quadrant by aligned squares of side eight. Each full tile contains 16 qualifying points, while the tiles meeting the circular arc and the axes contribute \(O(\sqrt T+1)\).

There are \((\log X)^2/(\log9\log25)+O(\log X)\) pairs with \(s\le X\). Bounding above with the independent conditions \(u9^b,v25^d\le X\), and below with the corresponding bounds \(X/2\), gives that estimate directly. Moreover \(\sum_{s\le X}s=O(X\log X)\), counting exponent pairs with multiplicity: the geometric sum over \(b\) is \(O(X)\) for each of \(O(\log X)\) values of \(d\), and the same holds with the roles interchanged. Apply the disk estimate to \(T=X-s\) and sum over the three families. The accumulated disk error is \(O((\sqrt X+1)(\log X)^2)\). This proves the formula, which measures total representations even if individual inputs have none.

OEIS requires \(x\le y\). Its sum has half the leading coefficient, since diagonal solutions contribute \(O((\sqrt X+1)(\log X)^2)\). The distinction matters when comparing a numerical count with the registered predicate.

## A calibration in the primitive class

Replacing the second odd base 5 by 3 gives the same first-moment proof with \(\log25\) replaced by \(\log9\). The ordered-sextuple mean increases by \(\log25/\log9\), even though Sun exhibited the unrepresented integer \(16{,}265{,}031\equiv7\bmod8\) for this variant. At this input there are 92 distinct admissible offsets in the variant and none leaves two squares. For the original mixed-base problem there are 129 distinct admissible offsets and 104 sextuples after imposing \(x\le y\). One identity is \(16{,}265{,}031=1+25+499^2+4002^2\). Counts here enumerate just the two versions of this specified input. This illustrates the individual exceptional values compatible with the first moment. [Sun's original question and same-base example](https://mathoverflow.net/questions/334474/)
