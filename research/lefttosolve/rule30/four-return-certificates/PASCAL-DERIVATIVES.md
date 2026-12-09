# Pascal's triangle in the initial-state derivatives of Rule 30

Fix any initial row in right-front moving coordinates, where each cell XORs its current value with the OR of its two western predecessors. Fix a target $j$ and an order $k\ge0$. Independently toggle the initial bits at the $k+1$ sites
$$j-2k,\quad j-2k+1,\quad j-2k+3,\ldots,j-1.$$
For $k=0$ the sole site is $j$. **The XOR of the output at $j$ over all $2^{k+1}$ initial choices, at time $t$, is $\binom tk\bmod2$.** This holds for every choice of all other initial bits. Common driving bits entering the strip from its western boundary can vary freely in time.

Write the stated XOR as $M_k(t)$. A cell's own initial toggle always complements its value, since its forcing depends only on its west. Therefore $M_0(t)=1$. For $k>0$, the two choices of the rightmost varied bit $j-1$ give complementary values there and equal values at $j-2$. The XOR of the two OR values forcing $j$ is exactly the complement of the bit at $j-2$. Summing over the remaining $2^k$ choices cancels this complement's constant one. The other variables are exactly the order-$k-1$ set for target $j-2$. Hence $M_k(t+1)=M_k(t)\oplus M_{k-1}(t)$. At time zero $M_k(0)=0$ for $k>0$, because the target was fixed. These are the binary Pascal initial values and recurrence.

## Recovering elapsed time from the controlled map

Take $w\ge3$ consecutive bits and allow arbitrary western driving bits common across initial rows. The map from the $2^w$ initial strings to their final strings determines elapsed time modulo the least power of two greater than $\lfloor(w-1)/2\rfloor$. Indeed, each $k=2^r\le\lfloor(w-1)/2\rfloor$ fits inside that strip and the measured derivative equals digit $r$ of $t$. The last identity follows from $(1+X)^t=\prod_{r:t_r=1}(1+X^{2^r})$ over the two-element field. Thus, whenever two control programs give the same map, their lengths agree modulo this power. A single observed initial string does not in general identify the elapsed time.

## Counting the remaining coefficients

At site $j$ numbered from zero, the output is its input bit XOR a Boolean polynomial in the $j$ lower bits. For fixed $t$ and each order $1\le k\le\lfloor j/2\rfloor$, the monomial on the specified support has coefficient $\binom tk\bmod2$ and every strict superset has coefficient zero. This follows by taking the specified mixed derivative with every remaining input free. Distinct supports in this list are incomparable by inclusion.

For $j=2h+s$, $s\in\{0,1\}$, the number of coefficients left free by these equations is
$$d_j=2^s\frac{2\,4^h+1}{3}.$$
Read backward from the target in pairs of distances $(1,2),(3,4),\ldots,(2h-1,2h)$. A monomial avoids every specified support if, up to its first absent odd-distance variable, each pair contains the odd variable alone. The first missing odd variable leaves two choices for its even partner and four choices for each following pair. If no odd variable is missing, one choice remains. When $j$ is odd, the unpaired western bit is free. Thus the number of different width-$w$ maps of any one prescribed length is at most $2^{d_0+\cdots+d_{w-1}}$.

The exponents for widths 1 through 8 are 1, 3, 6, 12, 23, 45, 88, 174. For widths four and five, the degrees of freedom allowed by these equations are all attained as the control words vary over lengths divisible by four. The exact finite group calculations prove this last statement by testing the full groups and their orders. [Four- and five-cell control groups](MIXED-DERIVATIVE.md)

The direct replayer checks all order-0 through order-9 formulas on 32 initial rows at all 128 times from 0 through 127. It sums 8,380,416 individual observed outputs in 40,960 separate checks and directly enumerates the admissible monomial counts at the tested sites. The Lean source proves the recurrence-valued identity on the full integer lattice; its pinned checker is pending. Run `node check-pascal-derivatives.js` for the direct finite calculation. This identity concerns perturbations of initial data and leaves the singleton center's limiting time frequency open.
