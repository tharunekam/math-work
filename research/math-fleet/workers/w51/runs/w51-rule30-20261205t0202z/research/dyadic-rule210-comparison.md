# An interior discrepancy at the same dyadic ages with a constant center

The lag-eight Rule 30 theorem compares the genuine singleton rows at ages $H-7$ and $H-15$, with $H=2^k$. For the nonlinear Rule 210 singleton, one can compute the same pair on the *entire common support cone*. There are exactly six disagreements in every 32 consecutive sites inside that cone, including intervals around the center. The Rule 210 center is white at every positive age.

Here Rule 210 updates by $L\mathbin{\mathrm{xor}}((1-C)R)$. The Rule 90 singleton has occupied sites only on the parity of the age. On those rows $CR=0$ everywhere, so the Rule 210 orbit from a single black cell agrees with the Rule 90 orbit. In particular the coefficient formula at site $j$ and time $t$ is zero for $t-j$ odd, otherwise it is $\binom{t}{(t-j)/2}$ modulo two. At even positive age the central binomial coefficient is even, since adding equal positive half-indices in binary introduces a carry. At odd age the center has the wrong parity. [Earlier comparison and local rules](all-period-barriers.md)

Take $k\ge4$ and write $j=H-y$ with $15\le y\le 2H-15$. Both observations are inside the support cones. If $y$ is even, both are white. If $y$ is odd, let $a=(y-7)/2$. The indices of the two binomial coefficients are $a$ and $a-4$. In the lowest $k$ binary digits, $H-7$ has zeros exactly in positions one and two, and $H-15$ in positions one, two and three. Lucas's parity test therefore makes the later site black exactly for $a\bmod16\in\{0,1,8,9\}$ and the earlier site black exactly for $a\bmod16\in\{4,5\}$. These sets are disjoint. Disagreement occurs exactly at
$$
y\bmod32\in\{7,9,15,17,23,25\}.
$$
For every $k\ge5$, $H$ is a multiple of 32. Thus the mask is fixed as a function of physical position throughout the common cone. Its zero residue contains the center.

This calculation isolates a limitation of an argument based solely on positive-density disagreements in the interior, even when both ages and the entire interval around site zero are specified. The Rule 30 statement has a different twelve-site mask. A proof exploiting that particular phase at the center would require an estimate that extends its proven domain to the center or another singleton-specific argument.
