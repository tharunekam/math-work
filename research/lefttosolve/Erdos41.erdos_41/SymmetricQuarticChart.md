# Classifying the symmetric quartic moment chart

Let \(K\) be a field of characteristic different from two and three, and let \(S=-S\subset K\). Write \(\gamma(x)=(x,x^2,x^4)\). Then \(\gamma(S)\) is an ordinary \(B_3\) set in the additive group of \(K^3\) if and only if \(S\setminus\{0\}\) is sum-free. Here sum-free excludes \(a+b=c\) among three nonzero members and permits repeated arguments.

In one direction take such a relation \(a+b=c\). The two triples \((a,b,-c)\) and \((-a,-b,c)\) have equal first, second, and fourth power sums. They are different as unordered triples: their products are negatives of one another and all three factors are nonzero. In the other direction, two triples with the same nonzero first power sum are identified by the quartic moment identity in *QuarticPairedMoments.lean*. A triple of parameters with first sum zero must include zero by the symmetric sum-free hypothesis. Its remaining entries are \(t,-t\), and its cubic power sum vanishes. Equality of the first and second power sums then implies equality of all first three power sums, which identifies the triples with multiplicity.

For a prime \(p\ge5\) the largest possible symmetric parameter set has exactly
\[
  1+\lfloor(p+1)/3\rfloor
\]
elements. Indeed, if \(T=S\setminus\{0\}\) is nonempty, Cauchy–Davenport gives \(|T+T|\ge\min(p,2|T|-1)\). Disjointness from \(T\) forces \(3|T|\le p+1\). The strict integer middle third \(\{x:p/3<x<2p/3\}\) is symmetric modulo \(p\), contains exactly \(\lfloor(p+1)/3\rfloor\) residues, and is sum-free; zero can be adjoined. This gives an exact endpoint within the symmetric field chart. If \(p=3k+2\), every extremizer is a nonzero scalar multiple of this example. In fact \(T\) then has size \(k+1=(p+1)/3\) and \(|T+T|=2|T|-1=p-|T|\). Vosper's theorem makes \(T\) an arithmetic progression of nonzero common difference \(d\). After dividing by \(d\), negation preserves the interval, so its left endpoint \(a\) satisfies \(2a+k=0\bmod p\). Hence \(a=k+1\) and the normalized interval is precisely the strict middle third. Adjoining zero is necessary to reach the stated maximum.

## Arbitrary parameter subsets

Even without symmetry the asymptotic density of a \(B_3\) parameter subset of the field chart is at most \(1/3\). Let \(s=|S|\), \(D=3s-p>0\), and let \(R\) count ordered triples in \(S\) summing to zero. For any \(1\le t\le s\), Pollard's inequality gives \(\sum_z\min(t,r_{S+S}(z))\ge t\min(p,2s-t)\). The residues outside \(-S\) contribute at most \((p-s)t\). Taking \(t=\lceil D/2\rceil\le s\), we have \(2s-t\le p\) and hence \(R\ge t(D-t)=\lfloor D^2/4\rfloor\).

When a triple has first moment zero, its fourth moment equals half the square of its second moment. This follows directly from the quartic identity in characteristic different from two and three. Thus the \(p\) second moments distinguish all unordered zero-sum triples of an ordinary field \(B_3\) chart, and \(R\le6p\). In particular \(\lfloor(3s-p)^2/4\rfloor\le6p\) whenever \(s>p/3\). The symmetric middle-third construction has the limiting density \(1/3\).

The leading constant persists under the simple integer encoding \(x\mapsto L_0(x)+B L_1(x)+C x\), where \(L_0,L_1\in[0,p)\) are the least residues of \(y^4,y^2\) with \(y=x-c\bmod p\), and \(0\le x<p\). This holds for every choice of \(B,C\) whenever the resulting row has one distinct site per parameter and is ordinary \(B_3\). For field-zero triples, the integer sum of \(x\)'s takes at most three values, all congruent to \(3c\bmod p\). After the second moment is fixed, each of the lower two integer digit totals takes at most three values as well. There are at most \(27p\) actual integer labels of field-zero triples; uniqueness of integer triple sums gives \(R\le162p\). Hence \(s\le p/3+O(\sqrt p)\). The four-digit construction with separate \(x\bmod r,\lfloor x/r\rfloor\) has the same conclusion: each fixed sum of the top parameters \(x\) gives at most three admissible sums of their remainders, as these sums lie in \([0,3r)\) in one residue class modulo \(r\). Each such choice identifies the quotient sum. This increases 27 to at most 81.

Pollard's inequality is stated in E. Nazarewicz, M. O'Brien, M. O'Neill and C. Staples, *Equality in Pollard's theorem on set addition of congruence classes*, Acta Arithmetica 127 (2007), Theorem 2. The counting application above is independent of the infinite unrestricted Erdős 41 conjecture.

https://www1.cmc.edu/pages/faculty/MONeill/papers/12/actarith1.pdf
