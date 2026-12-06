# Fixed first roots and fixed ratios for split Pell marks

In the rational Pell family a split adjacent mark has two positive integer roots \(r<s\). The parameters satisfy \(h=rs-1\), \(B=4h(h+1)/(s-r)^2\) integral and \(z^2=1+Bh\). The square-height family has \(r^2-3rs+s^2=-1\), as proved in [the preceding classification](SplitShapeBinaryOrbits.md).

## A finite divisor test for each first root

Write \(r=gR,\ s=gS,\ (R,S)=1,\ D=S-R\). The integer \(B=4hRS/D^2\) forces \(D^2\mid4h\). Since \(s=r+gD\), this is equivalent to both
\[
D\mid4(r^2-1), \qquad D\mid4(r^2-1)/D+4rg .
\]
For each \(r>1\), all \(g\mid r\) and all positive divisors \(D\mid4(r^2-1)\) suffice. Retain \((r/g,D)=1\), construct \(B\) and test the remaining square. At \(r=1\), \(s-1\mid4\) gives \(s=2,3,5\), and only \(s=2\) passes.

Through \(r=200000\), with unrestricted \(s\), the verifier tested 316,224,712 divisor congruences. Exactly 7,047,660 primitive pairs for \(r\ge2\) passed integrality. Twenty-seven independent prime tests reduced the exact square checks to 14, all of which were squares. Including \(r=1\), the solutions are the consecutive odd Fibonacci pairs in this interval and the additional pair \((25,105)\) with \(h=2624,\ B=4305,\ z=3361\). This bound on \(r\) is independent of the preceding bound on \(s-r\).

## Integral points for an entire ratio

For a fixed coprime \(R<S\), put \(P=RS,\ D=S-R,\ \lambda=(R+S)/D,\ \mu=\lambda^2-1=4P/D^2\). Any split instance satisfies \(h+1=Pg^2\). Its point
\[
 w=h+1,\qquad y=Dgz/2,\qquad y^2=w^3-2w^2+\frac{(R+S)^2}{4P}w
\]
is rational. The table search recognizes integral minimal models in which every \(g\) maps to integral abscissa.

For Cremona's minimal equation complete the square in its ordinate. If \(\xi\) is a listed rational integral root of the cubic, set
\[
 k=-(12\xi+b_2)/8,\quad \gamma=3\xi^2+b_2\xi/2+b_4/2 .
\]
At \(X=\xi+kw\) the cubic equals \(k^3w(w^2-2w+\gamma/k^2)\). We require \(k>0,\ \lambda^2=\gamma/(\gamma-k^2)>1\) to be a rational square. In the split case require \(k\) to be a rational square, and verify \(kP\) integral. Thus every admissible integer \(g\) occurs among the listed integral \(X=\xi+kPg^2\). The two extraction implementations use respectively \(4\sqrt{k}\) and \(8k\) as integers.

The 3,064,705 curve records give 88 distinct qualifying split ratios, each with \(kP\) integral. Across these complete ratios the sole solutions are \((R,S,g)=(1,2,1),(2,5,1),(5,13,1)\). The integer ratios covered are \(2,3,4,5,6,7,8,9,10,15,17,25,26,31,33,49,161\). For \(\lambda=3\), curve 768g1 has \(X=-3+8g^2\) and complete integral abscissas \(-3,0,3,5,72\). This gives only \(g=1\). For \(\lambda=2\), curve 576e3 has \(X=-6+27g^2\) and sole integral abscissa \(-6\).

## Other square classes

Write \(\lambda=u/v\) in lowest terms, \(\Delta=u^2-v^2,\ M=\Delta/\gcd(u-v,2)^2\). General admissible heights obey \(v^2\mid h,\ M\mid h+1,\ z^2=1+\mu h^2\). Put \(K=8k\). The cubic value at \(X=\xi+k(h+1)\) equals \(k^3(h+1)z^2/\mu\), so it is a rational square precisely when \(h+1\) belongs to the square class of \(2KRS\).

All 2,616 recognized combinations of ratio and square class are distinct. In 2,292 cases the congruences force \(X\) integral, giving an unrestricted determination for the whole square class at every height. To check this, write \(h=v^2t\) and take every \(t\bmod256\). Any residue for which \(K(h+1)\not\equiv0\bmod8\) has \(v_2(h+1)\le2\). Its valuation parity and odd unit modulo eight determine its local square class exactly. Require the class of \(2KRS\), \(h+1\equiv0\bmod\gcd(M,256)\), and \(1+\Delta v^2t^2\) square modulo 256. The receipt records each remaining nonintegral residue for the other 324 cases, whose result applies to integral \(X\). Across the entire integral \(X\) search the seven passing pairs \((\lambda,h)\) are \((3,1),(3,35),(2,56),(2,209),(7/3,9),(9/4,64),(3/2,144)\).

The earlier [Cremona manifest](../cremona-origins/cremona-origin-results.json) lists the 50 pinned input files and their Git object IDs. The integral-point data are from John Cremona, with the reviewed LMFDB reliability statement crediting the independent Sage and Magma computations. The committed receipt retains every minimal equation, integral abscissa list, model correspondence and passing parameter. Run the verifier with a checkout of the pinned ecdata repository.

~~~sh
node verify-split-shape-ratios.mjs path/to/ecdata
~~~

[Cremona data](https://github.com/JohnCremona/ecdata/tree/6fedd3ab463a70e52061ebc0b04832ad19fd2e01/intpts) · [Reviewed reliability statement](https://www.lmfdb.org/knowledge/show/rcs.rigor.ec.q)
