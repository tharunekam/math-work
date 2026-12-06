# A single exchange of exponents cannot produce equal moments

For all finite sets \(S,T\) of positive exponents with odd cardinalities and \(|S\setminus T|=|T\setminus S|=1\),
\[
  W_1(S)\ne W_3(T),\qquad
  W_d(U)=\sum_{I\subseteq U}d^{\overline{|I|}}\,2^{\sum_{i\in I} i}.
\]
The intersection may have any size and its elements may be arbitrarily far apart. Adjacency is unnecessary. Together with the existing subset exclusions, this rules out all pairs differing in at most two positions in the registered problem. The catalog spells each positive exponent as \(i+1\). [Registered statement and predecessor credit](https://github.com/lefttosolve2/open-math-agents/blob/44cb3788177094771154eeb2b8628c3b493571fe/reductions/oeis-a359795.R1.H2.R3.lean) · [Canonical subset, least-index and modulo-three lemmas](https://github.com/lefttosolve2/open-math-agents/blob/44cb3788177094771154eeb2b8628c3b493571fe/reductions/oeis-a359795.R1.H2.R1.lean)

## The two exceptional positions

Write \(S=H\cup\{a\}\), \(T=H\cup\{b\}\), where \(a,b\notin H\) and \(a\ne b\). If \(a<b\), replacing \(a\) by \(b\) strictly increases \(W_1\), and \(W_1(T)<W_3(T)\). Assume \(a>b\) and equality. For either moment its value minus 1 has two-adic valuation equal to the smallest exponent. Both sets therefore have the same minimum \(R\), which lies in \(H\). Modulo \(2^{R+2}\) only the constant and singleton terms contribute. At exponent \(R+1\) the ordinary bit must be the opposite of the exceptional bit, since the two coefficients of \(2^R\) are 1 and 3. Thus \(b=R+1\), \(a>R+1\), and \(H\) contains \(R\) but omits \(R+1\). Write \(M=2^R\), \(h=|H|\), \(p=h+2\), and \(x=2^a\). Then \(h\) is even and \(h\ge2\).

Give each subset \(I\subseteq H\) probability proportional to \((|I|+1)!\,2^{\sum_{i\in I}i}\). Its normalizing sum is \(W_2(H)\). Put \(j=|I|\) and \(K=h-j\). Since inserting weight \(w\) changes \(W_d\) by \(dwW_{d+1}\), equality says
\[
 x=\frac{W_3(H)-W_1(H)+6M W_4(H)}{W_2(H)}
   =\mathbb E\left[M(j+2)(j+3)+\frac{j+2}{2}-\frac1{j+1}\right].
\]
The even integer \(D=2Mp(p+1)+p-2x\) consequently satisfies
\[
 D=2M\,\mathbb E[K(2h+5-K)]+\mathbb E K+
        2\mathbb E\left[\frac1{h+1-K}\right]. \tag{1}
\]

## Rounding to a single even integer

Let \(r=\sum_{i\in H}2^{-i}\) and \(q=r/(h+1)\). The two specified bits of \(H\) give \(1/M\le r<3/(2M)\). Divide the total mass of each missing count \(k\) by the mass at \(k=0\), obtaining
\[
 z_k=e_k((2^{-i})_{i\in H})/\big((h+1)h\cdots(h+2-k)\big).
\]
Here \(z_0=1,\ z_1=q\), and \(z_{k+1}\le qz_k\). Indeed \((k+1)e_{k+1}\le r e_k\) by term counting, and \((k+1)(h+1-k)\ge h+1\) for \(0\le k<h\). Thus \(\Pr(K=1)\ge q(1-q)\). Summing the same inequality on translated tails gives \(\Pr(K\ge k)\le q^k\), so \(\mathbb E K\le q/(1-q)\).

Keeping just \(K=1\) in the first term of (1), and using \(1/(h+1-K)\ge1/(h+1)\), gives
\[
 D\ge4M(h+2)q(1-q)+2/(h+1)>4.
\]
For the strict bound, \(q\le1/4\) as \(h\ge2,M\ge2\), so \(q(1-q)\) increases throughout its range. At \(q=1/(M(h+1))\) the excess above 4 is \((6-4(h+2)/(M(h+1)))/(h+1)>0\).

For the other direction, \(K(2h+5-K)\le(2h+4)K\) for integral \(K\), and
\[
 \frac1{h+1-K}\le\frac{1+K}{h+1}.
\]
Inserting \(q<3/(2M(h+1))\), then \(M\ge2\), gives
\[
 D< \frac{6(h+2)+\tfrac34(1+2/(h+1))}{\,h+1-\tfrac34\,}
       +\frac2{h+1}.
\]
This decreases with \(h\). To see it, write the first fraction as \(6+(45/4+3/(2(h+1)))/(h+1/4)\). The bound is \(107/9<12\) at \(h=2\) and \(251/33<8\) at \(h=8\). For \(h=2,4,6\), the identity \(x/M=p(p+1)+(p-D)/(2M)\) puts this power of two respectively in the intervals \((18,21),(40,44),(71,74)\). None contains a power of two. For every remaining \(h\), the only even integer strictly between 4 and 8 is \(D=6\).

## The square obstruction

We have
\[
 2^{a+1}=2Mp(p+1)+p-6. \tag{2}
\]
The case \(p\equiv0\bmod3\) makes the right side zero modulo 3. For \(p\equiv2\bmod3\) the ordinary size \(h+1=p-1\) is 1 modulo 3, already impossible. Directly, if \(s=\sum_{i\in S}2^i\bmod3\), truncating the ordinary expansion past degree two gives \(W_1(S)\equiv 1+s+s^2-|S|\bmod3\). The exceptional moment is 1 modulo 3, and \(s+s^2\) takes only 0 and 2. This is the established canonical modulo-three obstruction.

It follows that \(p\equiv1\bmod3\). Equation (2) then gives \(2^{a+1}\equiv M+1\bmod3\). Its left side is nonzero, forcing \(M\equiv1\bmod3\); its value is now 2, so \(a\) is even. As \(R\) is also even, \(x/M=2^{a-R}\) is a square. But \(p\ge10\), \(M\ge2\), and
\[
 p^2<p(p+1)+(p-6)/(2M)<(p+1)^2 .
\]
This contradiction proves the theorem.

The replay computes all four full moments as integers, reconstructs (1) independently from the missing-subset masses, and checks the tail-ratio and two-sided estimates. Its finite profiles exercise the proof's integer identities and bounds. The argument above supplies the unbounded result. [Exact replay](verify_single_exchange.cjs) · [Replay output](single-exchange-check.json)
