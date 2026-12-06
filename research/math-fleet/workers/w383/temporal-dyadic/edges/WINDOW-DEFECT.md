# A finite-window correction for moving pair diagonals

Consider any Rule 30 strip observed from time $T$ through $T+\rho$, with $\rho=2^r$ and $r\ge1$. Encode each column during the first $\rho$ times by its cyclic word $A_j$. On the right the pair is $A_jA_{j+1}$. On the left it is $A_{j+1}A_{j+2}$, with one exterior column padded. Let $h=2$ on the right and $h=1$ on the left. For each offset $j$, read the true mismatch $d_j$ between column $j+2$ at times $T$ and $T+\rho$.

Put $c=T-1\bmod\rho$. At every phase except $c$, the cyclic successor is the true successor. At phase $c$ the two successors differ by $d_j$. Consequently the actual pair word is
$$B_j=\Delta A_{j+2}+A_j+A_{j+1}+d_j\delta_c.$$
All sums are in characteristic two. Linearity and the verified-form temporal difference identity give
$$\sum_{j<w}M_{h+j}B_j=F_0+F_w+\sum_{j<w}d_jM_{h+j}\delta_c.$$
Here $F_0,F_w$ are precisely the outer and inner two-column boundary terms. The extra term is determined by two sampled rows of the strip.

To determine its rank, rotate the origin of time and space so $c=\rho-1$. In the cyclic ring $\mathbb F_2[X]/(X^\rho-1)$, put $S=1+X+X^{-1}$. The Green numerator at phase $t$ is $(1+X+X^2)^t=X^t S^t$. The mask reads its coefficient of $X^{t-a}$, hence
$$M_a\delta_{\rho-1}(t)=[X^{-a}]S^t.$$
The columns at offsets $a$ and $-a$ agree by reflection. The antipodal column $\rho/2$ vanishes. Indeed, negation pairs all walks with antipodal displacement and fixes only the all-zero walk, whose displacement is zero. At offset zero the same involution leaves exactly that one walk and therefore the coefficient is one. For $0\le t,a<\rho/2$ there is no wrap-around from the opposite representative. The coefficient is zero for $t<a$ and one for $t=a$ because the walk using only one direction is then unique. These $\rho/2$ columns are independent. Finally $S^{\rho/2}=1+X^{\rho/2}+X^{-\rho/2}=1$, so every output is $\rho/2$-periodic.

In the original coordinates, let $b=T\bmod\rho$ and $e_a=\bigoplus_{j<w,\ h+j\equiv a\bmod\rho}d_j$. The entire correction vanishes if and only if $e_b=0$ and $e_{b+i}=e_{b-i}$ for $1\le i<\rho/2$. The opposite class $b+\rho/2$ is unrestricted. The full offset matrix has rank $\rho/2$. A restricted strip has rank equal to the number of represented non-antipodal reflection classes. For $\rho=16$ there are eight independent tests. In normalized offset order, the 16 impulse columns written as phase masks in hexadecimal are

    ffff a2a2 0c0c a8a8 f0f0 2020 c0c0 8080 0000 8080 c0c0 2020 f0f0 a8a8 0c0c a2a2

The earlier exact singleton return makes every $d_j$ zero. This criterion also identifies nonreturning windows having identical Green correction. The result concerns finite Green sums. It does not establish a limiting interior degree or center frequency.
