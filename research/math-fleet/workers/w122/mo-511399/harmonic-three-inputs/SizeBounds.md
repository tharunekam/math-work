# An effective bound for the harmonic four-mark parameters

Write $D=n^2-3$, $K=n(n^2-4)/a$, $T=n+Kb$ and $T^2-Dz^2=3$. All four-mark source parameters have $n\ge3$, $a,b,z>0$ and $a$ dividing $n(n-2),n^2-4,n(n+2)$. The three numerators have gcd dividing 8 (their differences are $2(n-2),2(n+2)$), so $a\in\{1,2,4,8\}$.

Multiplying the Pell equation by $a^2$ and reducing modulo $D$ gives $D\mid3b(b-2a)$. If $0<b\le a\le8$, this implies $D\le3a^2\le192$, hence $n\le13$. Exact substitution of $3\le n\le13$, the four admissible $a$, and $1\le b\le a$ yields no Pell solution. For instance, test whether $(T^2-3)/D$ is an integer square. Every positive source therefore has $a<b<c$.

Completing a square in the Pell relation yields
$$D\big((2bD+2a+b)^2-(2az)^2\big)=(21D-12)b^2-(12D-24)ab.$$
The right side is positive for $D\ge6$ and $b\ge a>0$, and strictly smaller than $21Db^2$. Set $R=2bD+2a+b$ and $V=2az$. Then $0\le V\le R-1$, and $R^2-V^2\ge2R-1>4bD$. Consequently $4(n^2-3)<21b$. Both the identity and the inequality are kernel-checked in ChebyshevSize.lean with Lean 4.33.1.

Different $n$ cannot supply the same normalized ordered coefficient triple. In fact $u=b/a$ survives normalization, and
$$c/a=n^2(n^2-4)^2u^3+3n^2(n^2-4)u^2+(3n^2-3)u+1$$
is strictly increasing in $n\ge3$ for $u>0$.

For every $b\le10^{12}$, the inequality restricts $n$ to 2,291,285 possible integers, without a separate cutoff on $n$. The exact norm-three continued-fraction search in chebyshev_unbounded_n.cpp visited 55,457,354 convergents and found 38 raw parameter tuples, representing 26 primitive curves. Their $n$ values are $3,4,6,9,18,24,42$. To reproduce, compile with a C++17 compiler and GMP (`-lgmpxx -lgmp`), then run with argument `1000000000000`. The bounded 128-bit recurrences are guarded by overflow checks. The norm and final squares use GMP. Output was replayed with a second build.

For completeness of the continued-fraction method, $\gcd(T,z)=1$ follows from $T^2-Dz^2=3$. Also $3\nmid z$, since otherwise $3\mid T$ and the equation would contradict reduction modulo 9. Write $T=3H+r z$ with $0\le r<3$. Then $r^2\equiv D\bmod 3$, $\gcd(H,z)=1$ and $|(\sqrt D-r)/3-H/z|=1/[z(T+z\sqrt D)]<1/(2z^2)$. Legendre's criterion makes $H/z$ a convergent. The continued-fraction recurrence uses signed complete quotients and tests the original equation exactly.

Seven of the 24 sources besides the two independently solved rank-five curves have all their Pell streams projected through $x\le10^{1000}$ in this packet. Each has precisely four marks in that range. The other 17 sources exceeded the selected 2,048-stream limit. The general four-mark identities and unconditional complete classification of the two rank-five specializations are in the existing sibling files.
