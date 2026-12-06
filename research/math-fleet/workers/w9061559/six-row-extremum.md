# The exact width of six-divisor obstructions for Erdős 711(i)

For an integer offset \(m\geq0\), let the window of width \(W\) consist of the integers \(m+1,\ldots,m+W\). The neighbors of \(D\subseteq\{1,\ldots,n\}\) are the slots in the window divisible by at least one member of \(D\). A Hall obstruction has fewer neighbors than members. Let \(W_6(n)\) be the largest integer width admitting an obstruction with exactly six divisors. The source's open-interval convention gives \(F(n)=\max_m f(n,m)\geq W_6(n)+2\).

**Theorem.** For every \(n\geq22\), put \(e=n-\mathbf1_{3\mid n}\). Then \(W_6(n)=3e-19\). For every \(n\) and \(W\geq2n\), any Hall obstruction has at least six members. The proof of the extremal formula below is analytic for \(n\geq50\). The last paragraph supplies a finite exhaustive verification for \(22\leq n<50\).

## The two sets of neighboring positions

Split the \(W\geq2n\) consecutive integers at their midpoint. Both halves contain at least \(n\) integers. For each \(d\in D\), pair the last multiple in the left half with the first multiple in the right half. Their difference is exactly \(d\), so different divisors yield different pairs. If the two halves contain \(u\) and \(v\) neighbor slots, then \(|D|\le uv\le\lfloor (u+v)^2/4\rfloor\). For \(1\le k\le5\) we have \(k>\lfloor(k-1)^2/4\rfloor\), ruling out a \(k\)-row obstruction. For a six-row obstruction, equality forces five slots split two and three, and every pair across the split occurs.

After reflection if needed, translate the five neighbors to \(0,a,b,c,e\) with \(0<a<b<c<e\). Reflection preserves divisibility by replacing each underlying integer by its negative, and a translation by the common period restores a nonnegative offset if necessary. The positions \(0,a\) are the two left vertices. The six divisors are the distinct differences \(Y\cup(Y-a)\) for \(Y=\{b,c,e\}\). In particular the outer difference \(e\) is itself a divisor and \(e\le n\). If the integer at position zero is \(z\), it satisfies \(\mathrm{lcm}(Y)\mid z\) and \(\mathrm{lcm}(Y-a)\mid z+a\). Conversely these requirements are compatible exactly when their gcd divides \(a\). One must additionally check for extra hits inside the candidate window. This check is included below.

## A six-row construction

Here take \(e=n-\mathbf1_{3\mid n}\), \(a=2\), and \(Y=\{e-4,e-4+\delta,e\}\), where \(\delta=3\) when \(5\mid e\) and \(\delta=1\) otherwise. All six differences are distinct. Their span is six. Any prime dividing both lcms divides the nonzero difference of a member of each row triple, so it is one of \(2,3,5\).

* Modulo four, the sets of residues for the two row triples are disjoint. For \(\delta=1\) the first occupies \(e,e+1\) and the second \(e+2,e+3\). For \(\delta=3\) they occupy \(e,e-1\) and \(e+2,e+1\). Thus the gcd is indivisible by four.
* Modulo three the residues of the first triple are \(e-1,e\), those of the second \(e,e+1\) in both cases. Each could contain a multiple of three simultaneously only when \(3\mid e\).
* For \(\delta=1\), the only cross-row pair separated by five is \(e,e-5\). For \(\delta=3\) it is \(e-1,e-6\). Our choice of \(\delta\) prevents the corresponding common divisor five.

The gcd divides two, and the Chinese remainder theorem gives \(z\). For a row \(d=y-x\) joining \(x\in\{0,2\}\) to \(y\in Y\), the consecutive predecessor and successor of this pair occur at \(2x-y\) and \(2y-x\). The latest predecessor, maximized over all rows, lies at \(8-e\). The earliest successor lies at \(2e-10\). For \(n\ge22\), these two points lie strictly outside \([0,e]\). Thus the consecutive slots strictly between them, of width \(3e-19\), contain precisely the five displayed neighbors. Adding a sufficiently large multiple of the combined period gives \(m=z+8-e\ge0\). The width of this construction is at least \(2n\) throughout the claimed range.

## Extremality for six rows

Write \(E\le n\) for the outer difference of any competing normalized shape, \(B=E-b\) and \(k=a+B\). Its six distinct divisors belong to \([E-k,E]\), so \(k\ge5\). The progression through \(0,b\) has an excluded predecessor at \(-b\). The progression through \(a,E\) has an excluded successor at \(2E-a\). A window containing exactly the five neighbors lies strictly between these points. Consequently

\[
 W\le3E-k-1.
\]

It suffices to consider \(W\ge3n-22\), the smaller of the two constructed widths. Then \(3(n-E)+k\le21\), whence \(k\le21\), \(E\ge n-5\). For \(n\ge50\), this gives \(E>2a+B\) and \(E>a+2B\), as each right-hand side is at most \(2k\le42\). Equivalently \(b>2a\) and \(2b-a>E\). The progression of the row \(b-a\) through \(a,b\) then has excluded bordering hits \(2a-b<0\) and \(2b-a>E\). This strengthens the bound to

\[
 W\le 3(E-k)-1.
\]

The cases \(k=5,6\) are decided by the differences inside \(Y=\{E-B,E-B+j,E\}\) with \(1\le j<B\). Our row triples overlap if \(a\in\{j,B-j,B\}\), which is forbidden.

| \(k\) | \((a,B)\) | Consequence |
|---|---|---|
|5|(1,4)|Distinctness forces \(j=2\). Both triples meet every residue modulo three, whereas three does not divide \(a\).|
|5|(2,3)|One of \(j,3-j\) equals two.|
|5|(3,2)|Each row triple consists of three successive integers. Both have an even member, whereas \(a\) is odd.|
|6|(1,5)|The first triple has two elements five apart, hence both parities. Both triples have an even member, although \(a\) is odd.|
|6|(2,4)|Distinctness forces \(j=1\) or \(3\). Both triples have a multiple of three if \(3\mid E\), although three does not divide \(a\).|
|6|(3,3)|The outer difference inside \(Y\) equals \(a\).|
|6|(4,2)|Both triples contain three consecutive integers and hence multiples of three, although three does not divide \(a\).|

These exhaust \(a\ge1\), \(B\ge2\). Thus \(k\ge6\), and \(k=6\) requires \(3\nmid E\). The preceding width bound is at most \(3n-19\) in all cases. When \(3\mid n\), either \(E<n\) or \(k\ge7\); both give \(W\le3n-22\). This proves sharpness for \(n\ge50\).

For the remaining \(22\le n<50\), every competing width meets the \(W\ge2n\) threshold supplied by our construction. The normalized shape classification therefore gives a finite exhaustive calculation. `six_rows.py` visits every quadruple \(1\le a<b<c<E\le n\). It checks the six differences, two congruences, and every position in \([0,E]\). The maximum legal width after those checks is the interval strictly between the nearest hit before zero and the nearest hit after \(E\). The script reconstructs an offset by CRT and directly checks every slot of each candidate against all six divisors. Running `python3 six_rows.py 49` reproduces the maximum \(3(n-\mathbf1_{3\mid n})-19\) at each \(22\le n<50\). Its shape count is \(\binom n4\), with additional work per shape to check the coordinates.

This theorem concerns six-row obstructions. Larger sets of divisors can sustain longer bad windows. Chen and Korsky's asymptotic lower bound for the unrestricted problem eventually exceeds every constant times \(n\) (arXiv:2607.26450). The 2026 computational report iis:2611.00471 observes six-element obstructions, gives exact global values through \(n=22\), and gives global open-interval lower bounds 273, 559 and 1118 at \(100,200,400\). The explicit construction here gives 283, 583 and 1183, respectively. The problem's uniform upper bound stays open.
