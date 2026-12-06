# Unique third coefficients at five sets of square-index inputs

Fix $a,b$ in the first column. The last column lists every positive integer $C$ for which the displayed three heights give square products on $(a,b,C)$. Each row has exactly one admissible coefficient after excluding the repetition $C=b$.

| $a,b$ | Three inputs | Squarefree kernels of $1+bx$ | All $C$ |
|---|---|---|---|
| $2,11$ | $4,12,39480$ | $5,133,1$ | $11,802001$ |
| $3,4$ | $1,8,2408$ | $5,33,57$ | $4,216319$ |
| $3,14$ | $1,16,901$ | $15,1,15$ | $14,55814$ |
| $7,16$ | $5,24,1344$ | $1,385,21505$ | $16,39289651$ |
| $3,40$ | $1,21,4880$ | $41,1,41$ | $40,1475$ |

Each $1+ax_i$ is square. Write $s_i$ for the three kernels. The remaining equations are $1+Cx_i=s_i P_i^2$. For a selected pair $x,y$, put $H=2xyC+x+y$, $D=\operatorname{sf}(xy s_xs_y)$. Then $H^2-DV^2=(y-x)^2$. The norm-one units for the rows are $(134,3),(109,6),(4,1),(43,2),(10249,20)$ on fields $D=1995,330,15,462,262605$. The first four rows use the first two inputs, and the last row uses the last two. Centering the norm solution as in [the initial coefficient proof](CoefficientThree.md) gives $2DV^2\le(y-x)^2(u-1)$, leaving $1,3,1,3,3$ seeds respectively. The verifier checks their completeness.

Let $t=\operatorname{sf}(s_1s_2s_3),W=tx_1x_2x_3$ and $e_i=W/x_i$. The twist $Y^2=t\prod_i(1+Cx_i)$ gives the monic equation with abscissa $WC$ and roots $-e_i$. The integral short transformation in the initial coefficient proof gives $a'=81\sum_{i<j}e_i e_j-27(\sum e_i)^2$ and $\Delta=9^6\prod_{i<j}(e_i-e_j)^2$. On the five rows these give $|a'|<10^{19}$ and $0<\Delta<10^{56}$. Hence the explicit Hajdu–Herendi constants satisfy $c_1<10^{38},c_2<10^{45}$. Their theorem gives $\log(1+C)<10^{145}$ and absolute norm exponent below $10^{147}$. [Hajdu–Herendi, Theorem 1](https://math.unideb.hu/sites/default/files/inline-files/ellracuj.pdf)

In each row the initial modulus 720,720 leaves four signed seed/index branches. Every final modulus has 187 digits. The independent scalar-trace verifier replays 12,518 modular lifting steps, checks the small representatives uniquely exhaust the index interval, and substitutes all reconstructed coefficients into each square equation. The receipt stores all primes, periods and residue counts. Run the first entry point to verify the stored certificate. The second regenerates it from the quadratic-algebra powers.

    node five-coefficient.mjs
    node five-coefficient.mjs generate
