# A uniform degree bound for every recurrent formula

Every rational formula \(X(t)\in\mathbb Q(t)\) giving positive integral inputs and square products for infinitely many integer parameters on [the quartic pencil](QuarticFourInputs.md) is a polynomial of **even degree at most 76**. For a polynomial square identity the upper bound is **72**. Combined with [the exact classification through degree nine](QuarticMixedThroughNine.md), any additional recurrent formula must have one of the 34 degrees \(10,12,\ldots,76\). An isolated input on a particular fiber need not arise from any recurrent formula.

Polynomiality, even degree, and the upper bound of two odd-multiplicity finite roots of \((1+X)(1+BX)(1+CX)\) follow from the preceding [mixed-height proof](QuarticMixedThroughSeven.md). Assume \(d=\deg X>0\). We work over \(\mathbb C(t)\). Put
\[
 x=BCX,\quad u=x+BC,\quad v=x+C,\quad w=x+B .
\]
The pairwise differences are \(C(B-1), B(C-1), C-B\), of degrees \(10,10,8\) respectively. The first two are monic. Their combined finite support consists of exactly 24 points. Indeed it is the disjoint union of the zero sets of \(C,B,J,Q,G\), of respective sizes \(8,2,6,4,4\), with the factorizations established previously. At each of these points only one pair coincides. A triple equality would require \(B=C\) with \(B=0\) or \(1\), whereas \(C(0)=1,\ C(1)=0\) when evaluated as a polynomial in \(B\).

Take the smooth projective curve \(L\) corresponding to \(\mathbb C(t)(r_1,r_2,r_3)\), where \(r_1^2=u,\ r_2^2=v,\ r_3^2=w\), and put \(n=[\mathbb C(L):\mathbb C(t)]\). Consider all four sign choices
\[
 f_{\sigma,\tau}=\frac{r_1+\sigma r_2}{r_1+\tau r_3}\qquad(\sigma,\tau=\pm1).
\]
None is identically \(0,1,\infty\), since \(u,v,w\) are pairwise distinct as functions.

**Exact sum of degrees.** At a finite pole of the ratio the numerator cannot vanish, since that would imply a triple coincidence. Summing the denominator orders over the four signs gives twice the order of \((r_1-r_3)(r_1+r_3)=u-w\). Thus the total finite pole order of the four functions is \(2n\deg(B(C-1))=20n\).

At a place over infinity with ramification index \(e\), the roots all have the same pole order \(e(d+10)/2\), with leading coefficients differing only by sign. For each pair of roots one choice of sign therefore has that full pole order and the other has order dictated by their product \(u-v\) or \(u-w\). These two products both have pole order \(10e\). Of the four ratios, exactly one has a pole of order \(ed\); one tends to zero and two have finite nonzero limits. In the two latter cases the limit is 1, since the large sums have the same leading term and the two differences of squares are monic of the same degree. This also proves each individual ratio is nonconstant: its value at infinity belongs to \(0,1,\infty\), none of which it equals identically. Summing over infinity gives \(nd\). Counting poles on the projective curve yields the exact identity
\[
 \sum_{\sigma,\tau}\deg f_{\sigma,\tau}=n(d+20).
\]

**Three fibers and ramification.** For any nonconstant rational function \(f\) on a smooth complex projective curve of genus \(g\), Riemann–Hurwitz gives
\[
 \deg f\ \le\ 2g-2+\#f^{-1}(\{0,1,\infty\}).
\]
Indeed the ramification over those three values is \(3\deg f-\#f^{-1}(\{0,1,\infty\})\). This is the characteristic-zero function-field unit-equation estimate; see [Evertse and Győry, Theorem 5.2.1](https://math.unideb.hu/sites/default/files/upload_documents/version-210614_0.pdf#page=136) for its usual function-field formulation.

Let \(b\le2\) be the number of odd roots of the original product outside the 24 fixed points. The map \(L\to\mathbb P^1_t\) can ramify only at these fixed points, the \(b\) additional points, or infinity. Away from the fixed points the three radicands are pairwise unequal and \(BC\ne0\). Hence at most one vanishes, and an odd order would give an odd root of the original product. Every local ramification index is at most two, since over a complex formal Laurent series field all units have a square root. The three fibers of each \(f_{\sigma,\tau}\) lie above the fixed points and infinity: finite values 0, 1 or infinity require two equal radicands. This last observation is why the two additional points have a smaller cost in the bound.

Sum the three-fiber estimates for the four functions and substitute Riemann–Hurwitz for \(L\to\mathbb P^1_t\) into the four copies of \(2g-2\). The constant contribution is \(-8n\). At any point over one of the 24 fixed points or infinity, the four functions together contribute at most four fiber incidences; adding \(4(e-1)\) for ramification gives at most \(4e\). Summing over that base point gives at most \(4n\). Over an additional point there are no fiber incidences and total ramification at most \(n/2\), hence contribution at most \(2n\). Consequently
\[
 n(d+20)\le -8n+25(4n)+2bn=n(92+2b),
 \qquad d\le72+2b\le76 .
\]
For an exact square identity \(b=0\). This is a uniform upper bound even when the exceptional quadratic square class varies with the proposed input.
