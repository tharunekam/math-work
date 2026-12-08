# The leading 29-adic digit of both reciprocal cubic units

Let $O=\mathbb Z[t]/(t^3+3t-18)$, $e=-71+7t+11t^2$ and $f=9577+2675t+1193t^2$. For $g=e,f$ respectively, let $D_g$ be the vector $(14,12,7)$ or $(15,17,22)$ in the basis $1,t,t^2$. For every $k\ge0$ and integer $h\ge0$ one has
$$
g^{24\cdot 29^k h}\equiv 1+29^{k+1} hD_g\pmod {29^{k+2}O}.
$$

Direct polynomial reduction gives $ef=1$ and $(g^{24}-1)/29\equiv D_g\pmod{29O}$. If $z=1+29^a u$ with $a\ge1$, then $z^{29}\equiv1+29^{a+1}u\pmod{29^{a+2}O}$. In the binomial expansion the coefficients with degree 2 through 28 are divisible by 29; the degree-29 term is divisible by $29^{29a}$. This proves the displayed congruence for $h=1$ by induction. Raising to $h$ proves the general case because $2(k+1)\ge k+2$.

For positive $n$ with $24\nmid n$, the quadratic coefficient of $g^n$ is a unit modulo 29, as the complete 24-entry residue tables in the receipt show. For $24\mid n$ its valuation is exactly $1+v_{29}(n)$, since the quadratic entries of $D_e,D_f$ are nonzero. Thus the elements of the two power sequences with vanishing quadratic coefficient modulo $29^a$ occur precisely at the multiples of $24\cdot29^{a-1}$, for each $a\ge1$. This also determines the exact order of either unit in $(O/29^a O)^\times$.

The JavaScript replay multiplies polynomials by ordinary convolution and removes terms in degrees 4 and 3 with $t^3=18-3t$. It compares the leading congruences for both units in all three coordinates at 64 consecutive depths and eight exponents per depth. Its 1,024 comparisons check finite arithmetic independently of the Lean module. W16 supplied the 29-adic zero-coordinate module. The independent stock kernel chain is recorded under run 47981975876 at commit 88e4c85b17bc19a5ddcb9941bcc6bc4fb78c586a; its status at this checkpoint is queued.
