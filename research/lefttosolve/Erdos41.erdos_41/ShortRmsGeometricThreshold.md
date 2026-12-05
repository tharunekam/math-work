# A 3/2 obstruction on ranks below 2^2991

Every injective ordinary integer B₃ row on the one-based ranks $(2^{2251},2^{2991}]$ has some rank $i$ with $2a_i>3i^3$. More precisely, set $A=512$, $B=511$, $J=65536$, and
$$U=\left\lfloor B^{4J}/2^{2250}\right\rfloor,\quad k_j=\lfloor K_j/U\rfloor,\quad t_j=\lfloor T_j/U^3\rfloor,$$
where $K_j=A^{4(J-j)}B^{4j}$ and $T_j=K_j^3$. Every dilated shell $(2s k_J,2s k_0]$, $s$ a positive integer, contains a violation. The verifier checks $k_J=2^{2250}$ and $k_0\le2^{2990}$. This reduces the explicit 3/2 horizon while using exactly the same 3073 offset tests and eleven pairs of coefficients as RmsGeometricThreshold.md.

## Loss from rounding

Write $R=65536$. The smallest unrounded rank and physical cell widths are $(A^4-B^4)B^{4(J-1)}$ and $(A^{12}-B^{12})B^{12(J-1)}$. This follows from the bin width formula and $A\ge B$. The verifier checks that these are at least $RU$ and $RU^3$, and that $H=T_J\ge RU^3$. For any integers $x\ge y$ and positive divisor $v$, the difference between $v(\lfloor x/v\rfloor-\lfloor y/v\rfloor)$ and $x-y$ is the difference of the two remainders, whose absolute value is less than $v$. Thus if $x-y\ge Rv$, rescaled widths lie between $(1-1/R)(x-y)$ and $(1+1/R)(x-y)$. The same comparison for $H'=\lfloor H/U^3\rfloor$ uses $y=0$.

The rank test uses the original coefficient table and heights. Its original accepted pair of physical cells $T_j+T_k\le T_u$ remains accepted because $\lfloor T_j/U^3\rfloor+\lfloor T_k/U^3\rfloor\le\lfloor (T_j+T_k)/U^3\rfloor$. Each new rank upper bound obeys $k_j^3\le t_j$. Write $S,Q,C,M,N$ for the original closed signal lower bound, weighted vertex charge mass, test cost, maximum charge and top rank. Include the factor $96^2$ in $Q,M$. With primes on the analogous compressed quantities, the preceding width bounds give
$$R^2U^2S'\ge(R-1)^2 S,\quad RUQ'\le(R+1)Q,\quad RU^3C'\le(R+1)C,$$
$$RU^3 H'\ge(R-1)H,\quad U^3H'\le H,\quad UN'\le N.$$
The signal comparison applies to the retained diagonals individually and then uses nonnegativity on the other entries. For the test cost the bottom cell has width $2H'$ and obeys the same upper bound.

The exact scalar replay verifies
$$2(R-1)^6(HS)^2>3C\big[8R^4(R+1)^2H^2Q+16R^5(R+1)UHN^3M\big].$$
Multiplying the desired compressed inequality by $R^6U^{10}$ and substituting the displayed bounds proves $2(H'S')^2>3(8H'^2Q'+16H'N'^3 M)C'$. Its scalar margin is 5923 ppm. A rank dilation by $2s$ and physical dilation by $12s^3$ then contradict the necessary finite B₃ test under a 3/2 deadline. The signed capacities and all Fourier estimates are absent from this finite calculation.

## Reproduction

Run `node verify_short_rms_geometric_threshold.mjs`. The native receipt records the exact binary lengths, margin and endpoints. The all-rank kernel certificate is tracked separately.
