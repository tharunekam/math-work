# The units-present norm is locally compatible and has no polynomial trajectories

Keep the units-present case of the [even-position digit construction](sparse-even-digit-norm.md). Its required quadric is
\[
       H(x,y,B)=11x^2-10y^2-160B^2=25.
\]

For every positive integer \(M\), infinitely many of these Sidon inputs have \(8D(m)+1\) congruent to a square modulo \(M\). Write \(M=NM'\), where \(N\) contains only the prime factors 2 and 5 and \(M'\) is prime to ten. Choose \(L>0\) divisible by the order of 100 modulo \(M'\), using order one when \(M'=1\), and large enough that \(10N\mid100^L\). For any positive multiple \(r\) of \(M'\), use
\[
       S=\{0\}\ \cup\ \{L(2^i+1):1\le i\le r\}.
\]
Before scaling by \(L\), a sum of two positive members is even and a sum with zero and a positive member is odd. Sums of two positive members are unique, since subtracting two gives the sum of two powers of two, with distinct binary representation for diagonal and off-diagonal cases. Thus \(S\) is Sidon. Consecutive positive exponents grow at ratio tending to 2.

For the resulting \(F,B,x=4F+1\), we have \(F\equiv B\equiv1\bmod M'\) and \(F\equiv1,B\equiv0\bmod10N\). The exact identity \(10(8D(m)+1)=11x^2-160B^2-25\) gives \(8D(m)+1\equiv9\bmod M'\) and \(8D(m)+1\equiv25\bmod N\). Choosing \(y\equiv3\bmod M'\), \(y\equiv5\bmod N\) gives a square modulo \(M\) by CRT. The conclusion is for each fixed modulus, and supplies no integer square.

Over the rationals, the homogeneous form \(H\) is anisotropic. If \(H(X,Y,Z)=0\) for a primitive nonzero integer triple, modulo eleven we get \(Y^2\equiv6Z^2\bmod11\). The element 6 is a nonsquare, so both \(Y,Z\) are divisible by eleven, and the original equation then forces \(11\mid X\). This contradiction proves anisotropy. Consequently no nonconstant rational polynomial triple \(x(t),y(t),B(t)\) can have \(H=25\): at twice the maximum degree the coefficient would be \(H\) of a nonzero rational vector, which cannot vanish. The rational point \((5,3,1)\) lies on \(H=25\); this argument restricts polynomial parametrizations only.
