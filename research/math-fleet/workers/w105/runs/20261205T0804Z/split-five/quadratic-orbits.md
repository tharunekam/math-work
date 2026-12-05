# Quadratic families in Sun's four-square problem

For \(p\in\{3,5\}\), put \(S_p=\{2^a p^b : a,b\ge0\}\). Choose
\(D\in S_p\) and a representation \(D=R^2+S^2\) with \(R\in S_p\)
and \(S\ge0\). Let \(x,y\) be arbitrary nonnegative integers with at
least one of them in \(S_p\). For every \(j\ge0\),
\[
D^j(x^2+D y^2)=v^2+s^2+t^2
\quad\text{for some }v\in S_p,\ s,t\ge0.
\]
Consequently, adding **any** square from the other restricted set gives
an actual Sun representation. The first restricted square is fixed when
\(p=5\), and the second is fixed when \(p=3\).

**Proof.** The identity
\[
D(x^2+D y^2)=(D y)^2+D x^2
\]
acts on the pair by \((x,y)\mapsto(D y,x)\). It preserves membership of
at least one coordinate in \(S_p\), since \(S_p\) is closed under
multiplication. Iterate this identity \(j\) times. For the resulting
pair \((X,Y)\), expand \(X^2+D Y^2=X^2+(R Y)^2+(S Y)^2\).
If \(X\in S_p\), take \(v=X\). If \(Y\in S_p\), take \(v=R Y\).

Examples for \(p=5\) are given by the triples
\[
(D,R,S)=(2,1,1),(5,1,2),(10,1,3),(25,4,3),(50,1,7),(125,2,11).
\]
For each \(q\in S_p\), the triple \((q^2D,qR,qS)\) also meets the
hypotheses. The same construction for \(p=3\) includes \((2,1,1)\)
and its \(S_3\)-square multiples.

In particular, choose \(p=D=5\), \(x=t\), \(y=2^c\), and fix the first
restricted root \(2^a3^b\). The resulting family is
\[
(2^a3^b)^2 + 5^j(t^2+5\cdot 4^c).
\]
The second restricted root, followed by the two free roots, may be
chosen to be
\[
\begin{array}{c|ccc}
j&v&s&t'\\ \hline
2k&2^c5^k&5^k t&2^{c+1}5^k\\
2k+1&2^c5^{k+1}&5^kt&2\cdot5^kt .
\end{array}
\]
With \(a=b=c=0\) and \(t\) coprime to 6, every member is \(7\bmod24\),
for every \(j\). This includes the entire sequence \(1+6\cdot5^j\).
