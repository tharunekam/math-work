# How often the minimum second restricted root equals 3,125

Let \(s(n)\) be the smallest \(2^c5^d\) occurring in a representation of \(n\) by Sun's four squares. For every \(\epsilon>0\), all sufficiently large real \(X\) satisfy
\[
 \#\{n\in\mathbb N:X<n<2X,\ n\equiv7\pmod8,\ s(n)=3125\}\ \ge X^{1-\epsilon}.
\]
In particular, the number of these inputs in every dyadic interval has logarithm asymptotic to \(\log X\).

## Placing the representations in the interval

Take \(E\) minimal with \(9^E>2X\). In the [covering construction](least-second-3125.md), choose the 43 infinite prime chains independently of \(E\). Its congruences produce a modulus \(M\) with \(\log M=o(E)\) and two coordinate classes modulo \(M\). Write \(T=1+3125^2\). Every choice of nonnegative representatives \(x,y\) gives \(n=T+x^2+y^2\) with \(n\equiv7\pmod8\). Whenever \(n<9^E\), the exclusions in that proof rule out all smaller second restricted roots. The chosen pair of restricted roots \(1,3125\) attains the minimum.

Here \(E=(\log X)/\log9+O(1)\), so \(M=X^{o(1)}\). Choose each of \(x,y\) in its prescribed class in \([3\sqrt X/4,4\sqrt X/5]\). Each interval contains at least \(\sqrt X/(20M)-1\) representatives. The number of resulting ordered pairs is therefore \(\gg X/M^2\). They satisfy
\[
 T+9X/8\ \le\ n\ \le\ T+32X/25\ <\ 2X
\]
for large \(X\).

## Bounding repeated values of the square sum

Let \(L=\lfloor\sqrt X\rfloor\) and \(D=L/M\). Count ordered collisions \(x^2+y^2=z^2+w^2\) within the two prescribed coordinate classes and \(0\le x,y,z,w\le L\). There are at most \((D+1)^2\) collisions with \(x=z\), since then \(y=w\). For all others, interchange the pairs if necessary to arrange \(x>z\), which implies \(w>y\). Put \(x-z=ga\), \(w-y=gb\), where \(g>0\) and \(\gcd(a,b)=1\). Factoring the differences of squares gives
\[
 a(x+z)=b(w+y).
\]
Consequently \(x+z=bt\) and \(w+y=at\) for a positive integer \(t\). The four parameters \(a,b,g,t\) recover the four coordinates from their sums and differences.

Let \(m=\max(a,b)\), and write \(x_0,y_0\) for the two prescribed coordinate classes. Both differences are divisible by \(M\), so \(M\mid g\). Since \(g\le L/m\), there are at most \(D/m\) choices for \(g\) and one must have \(m\le D\). The congruences
\[
 bt\equiv 2x_0\pmod M,\qquad at\equiv 2y_0\pmod M
\]
determine at most one class for \(t\) modulo \(M\). Indeed, the difference between two possible values is killed modulo \(M\) by both \(a\) and \(b\), and these are coprime. As \(t\le2L/m\), there are at most \(1+2D/m\le3D/m\) choices for \(t\). Counting at most \(2m\) ordered pairs \((a,b)\) of maximum \(m\), summing over \(1\le m\le D\), and accounting for both orientations bounds the number of collisions by \(O(D^2\log(2D))\).

Let \(P_n\) count the selected ordered pairs with value \(T+x^2+y^2=n\). Cauchy–Schwarz and the collision estimate give
\[
 \#\{n:P_n>0\}
 \ \ge\frac{(\sum_nP_n)^2}{\sum_nP_n^2}
 \ \gg\frac{D^2}{\log(2D)}
 \ \gg\frac{X}{M^2(1+\log X)}.
\]
Since \(\log M=o(\log X)\), this lower bound exceeds \(X^{1-\epsilon}\) for every fixed \(\epsilon>0\) once \(X\) is sufficiently large.
