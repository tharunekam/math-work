# What the two calibrated edges can determine

Write $H=2^k$, $J=41(k-9)$ and take $k\ge10$. Compare the singleton rows at ages $H-15$ and $H-7$. The western clock bound gives a common stabilized phase through depth $J$. Its proven stabilization time is at most $328(2^{k-9}-1)<(41/64)H\le H-15$, and the relevant periods divide $H$. The rightmost physical site covered by both western estimates is $-H+7+J$: the two western depths there are $J$ and $J-8$. The eastern twelve-site mask is guaranteed starting at $H-k-7$. Thus these two certified coordinates are separated by
$$
2H-J-k-14=2^{k+1}-42k+355.
$$
For sufficiently large $k$ both intervals miss the center. [Western clock bound](carry-spacing/western-clock-spacing.md) · [Eastern phase calculation](dyadic-edge-calibration.md)

There is an exact finite-information obstruction. At age $u=H-15$, compare the genuine row with a second finite row differing just at physical site $-8$. Both initial centers coincide. The rightmost discrepancy advances by one site per tick because the two remaining inputs at its next receiving site agree and Rule 30 uses XOR with its left input. Thus the centers after eight ticks are opposite. One evolution exhibits lag-eight agreement at the center and the other exhibits disagreement.

At elapsed time $s$ the full discrepancy cone lies in $[-8-s,-8+s]$. With respect to the original moving edges $-(u+s)$ and $u+s$, every discrepancy has western depth at least $H-23$ and eastern depth at least $H-7$. At subsequent comparison ages the two evolutions therefore still have identical bits in both uniform calibrated collars for every dyadic exponent $m$ with $41(m-9)<H-23$ and $m<H-7$. Those common observations include the known lag-eight disagreement mask. The second evolution begins from a perturbation of an intermediate row. A full proof must either use its absence from the prescribed singleton history or obtain stronger information reaching the center. [Triangular reconstruction criterion](../lean/Rule30FirstProbe.lean)
