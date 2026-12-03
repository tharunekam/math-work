# Binary digits and the odd part of a possible period

Let $C_m(j)$ denote the coefficient of $z^j$ in $(z^{-1}+1+z)^m$ over $\mathbb F_2$. Write $s_2(m)$ for the number of ones in the binary expansion and $v_2(n)$ for the 2-adic valuation of positive $n$. In the following parity identities the right sides are reduced modulo two.

$$C_m(0)=1,\qquad C_m(1)=v_2(m+1),\qquad U_m:=\sum_{j<0}C_m(j)=s_2(m).$$

Indeed the distribution at $2n$ is that at $n$ stretched by two. To reach $2n+1$ convolve it with the three-point stencil. Only the central point can send mass to zero, with weight one. The coefficient at 1 is zero for $2n$ and $1+C_n(1)$ for $2n+1$. This gives the trailing-ones recurrence. Every strictly negative point at age $n$ contributes three negative points with multiplicity at age $2n+1$, and the central point contributes one. Thus $U_{2n}=U_n$ and $U_{2n+1}=U_n+1$, which proves the digit-sum formula by induction.

Now let $H=2^k$, $s=H+r$, $0\le r<H$, and $L=mH$ for any $m\ge2$. The homogeneous Rule 150 operator at that length has coefficients $C_m(j)$ at offsets $jH$. Since the starting Rule 30 row has support in $[-s,s]$, only $j=0,\pm1$ can contribute to the center. Therefore, with $E(s,L)$ the horizontal-11 source parity defined in the symbolic note,

$$c(s+L)+c(s)=E(s,L)+[v_2(m+1)\bmod2]\,[x(s,-H)+x(s,H)].$$

For the restricted interval in the symbolic edge proof, the coefficient prefix up through the exponent $m-2$ of $(1+z+z^2)^m$ equals $U_m+C_m(1)$. It has parity $w_m=(s_2(m)+v_2(m+1))\bmod2$. The congruence condition in the coefficient extraction is independent of $m$ because $Q\mid H$. Consequently the contribution of each admissible single edge diagonal is $w_m$ times its contribution at $m=2$, where $w_2=1$.

## Outer strips vanish throughout the whole block

Choose $4\mid m$ with $s_2(m)$ even. Given $k\ge1$ and any $0\le d\le k-1$, set $Q=2^{d+1}$, so $Q\mid H$. Consider depth $j\le d$ on either edge. The source age is $t=s+i$. Its kernel depth is $L-1-s+j-2i$. Each horizontal-pair source on this diagonal is $Q$-periodic throughout the ages in use by the known diagonal bounds. On the right the depth-zero source vanishes. For any active phase $i=b\pmod Q$, $0\le b<Q$, the finite sum in the symbolic note gives the coefficient of degree $L-1-s+j-2b$ in

$$A^{Q-1-b}\frac{A^L+z^{2L}}{1+z^Q},\qquad A=1+z+z^2.$$

The extracted degree is below $2L$. For every exponent $u$ of $A^{Q-1-b}$, set $K=(m-1)H-r-1+j-2b-u$. Since $0\le2b+u\le2Q-2$, $0\le r<H$ and $j<H$, one has $(m-4)H\le K<mH$. If $Q$ does not divide $K$, the contribution is zero. Otherwise it is the prefix parity of $A^m$ ending at $\lfloor K/H\rfloor$, one of $m-4,m-3,m-2,m-1$. The last prefix has parity $U_m=0$. The other three agree with it because $4\mid m$ and Frobenius gives $C_m(1)=C_m(2)=C_m(3)=0$. This proves cancellation separately for every phase and every one of the first $k$ diagonals on either side, for every offset $0\le r<H$.

For any proposed period $P=2^e q$ with $q$ odd, choose $b$ equal to the binary length of $q$ and take $m=4q(2^b+1)$. It is a multiple of $4q$, and its binary expansion consists of two disjoint shifted copies of $q$. Its digit sum is even and $m\le8q^2+4q$. For $k\ge e$, $P\mid mH$. An eventual period therefore forces even parity of the remaining interior sources throughout every sufficiently late complete block. Proving that those interior parities are odd somewhere for arbitrarily late scales is the unresolved Rule 30 step.

Quadratic order for this type of multiplier has an arithmetic obstruction. For $q=2^b-1$ with odd $b$ and $1\le j\le2^b$, the two $b$-bit blocks of $jq$ are $j-1$ and its complement $2^b-j$. Its digit sum is $b$, odd. Thus the least positive $q$-multiple of even digit sum is $q(q+2)=2^{2b}-1$. Requiring divisibility by four can only raise that lower bound.

The companion script checks the three digit identities for $0\le m\le255$ and tests the source and edge formulas on actual single-seed rows for $1\le k\le4$, $2\le m\le24$. It uses direct Rule 150 kernels and actual horizontal-11 sources. The underlying inhomogeneous evolution and diagonal periodicity identities are due to the published sponsor kit. This argument uses the geometric phase calculation in `rule30/dyadic-symbolic/SOURCE-PARITY.md`. No Lean verification of this generalization has been performed.
