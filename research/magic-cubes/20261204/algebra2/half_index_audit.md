# The half-index relation as an exact bilinear test

Fix a positive additive rectangle of rational roots with rows \((1,r)\) and \((s,z)\), where \(r,s>1\) and \(z^3=r^3+s^3-1\). On \(Y^3-X^3=r^3-1\) let \(R=(1,r)\), \(P=(s,z)\), with the usual rational flex as group identity. Then
\[
 R=\pm2P\quad\Longleftrightarrow\quad R=2P
 \quad\Longleftrightarrow\quad z(s-r)=s.
\]
Under any of these equivalent conditions both \(s>r\) and \(H(s)>H(r)\), where \(H\) is the projective multiplicative height. There is no hypothesis on the Mordell–Weil rank.

Set \(v=z/s>1\). Scaling all roots by \(1/s\) gives \(P=(1,v)\). Tangent intersection on the scaled difference cubic gives
\[
 2(1,v)=\left(\frac{v(2-v^3)}{1+v^3},\frac{2v^3-1}{1+v^3}\right).
\]
Negation sends a difference pair \((a,b)\) to \((-b,-a)\), so the lower root of the negative double is strictly negative. The positive double can be the scaled \(R=(1/s,r/s)\) only if \(1<v^3<2\). Then
\[
 r=\frac{2v^3-1}{v(2-v^3)},\qquad
 s=\frac{1+v^3}{v(2-v^3)},\qquad
 z=\frac{1+v^3}{2-v^3},\qquad s-r=\frac1v=\frac{s}{z}.
\]
Conversely if \(z(s-r)=s\), substituting \(r=(z-1)/v\), \(s=z/v\) into the rectangle equation gives
\[
 \big((2-v^3)z-(1+v^3)\big)(z^2-z+1)=0 .
\]
The quadratic factor is positive on the real line, and positivity of \(z\) forces \(1<v^3<2\). The first factor recovers exactly the double displayed above. Thus in an unnormalized positive rectangle with roots \((a,b;c,d)\), the test is the integer bilinear relation \(d(c-b)=ac\) after common denominators are cleared.

For primitive \(v=A/B\) put \(U=2B^3-A^3>0\). The axis roots share denominator \(AU\) before reduction, with respective numerators \(B(2A^3-B^3)\) and \(B(A^3+B^3)\). The factor \(B\) is coprime to \(AU\); both cubic factors are coprime to \(A\) and to \(B\). The gcd of the first cubic factor with \(U\) divides \((2A^3-B^3)+2U=3B^3\), and the gcd for the second divides \((A^3+B^3)+U=3B^3\). Thus each divides three, including the exact prime-power restriction. Reduction mod three gives both gcds equal to \(g=3\) if \(3\mid A+B\), and \(g=1\) otherwise. The reduced denominators coincide. Since \(r,s>1\), the height difference is the difference of their reduced numerators:
\[
 H(s)-H(r)=BU/g>0.
\]
The far corner \(z\) has reduced denominator \(U/g\), smaller than either axis denominator by precisely \(A\). All points and denominators used here are finite and nonzero; the conditions \(r,s>1\) exclude the degeneracies and the tangent denominator \(1+v^3\) is positive.

The normalized root difference lies in \((2^{-1/3},1)\). The two functions \(r(v)\), \(s(v)\) are strictly increasing on \(1<v<2^{1/3}\): the derivative numerator of \(r\) over \(v^2(2-v^3)^2\) is \(2(v^3+1)^2\), and that of \(s\) is \(v^6+8v^3-2>0\). Consequently, at a fixed normalized smallest corner, any directed graph of half-index links \(r\longrightarrow s\) has indegree and outdegree at most one, and strict increase rules out directed cycles. On the four axis vertices of a particular grid these links form disjoint paths. There is no relation of this type outgoing from a numerically largest or a maximum-height vertex.

