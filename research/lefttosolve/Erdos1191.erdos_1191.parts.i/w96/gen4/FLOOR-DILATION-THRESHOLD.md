# Sharp slopes for universal floor dilation of a Sidon sequence

For a real α≥0, send each integer mark n to f(n)=⌊αn⌋. The following classification concerns preservation of **every strictly increasing Sidon tuple**, including its strict increase.

**Classification.** This property holds exactly for all α≥2 and the exceptional slopes α=2−1/q, where q is any positive integer. Among irrational slopes the exact threshold is 2. In particular 3/2, 5/3 and 7/4 each work universally, and there are irrational failing slopes arbitrarily close to each one below 2.

For indices with a+b<c+d, the dilated real pair sums are separated by at least α. The rounding error of one pair lies in [0,2), so flooring strictly preserves the order between these pair sums for α≥2. Equality of new sums therefore implies equality of old sums. This proves the Sidon assertion. Strict increase follows from α≥1. For α=(2q−1)/q the fractional part of every αn is at most (q−1)/q. The entire spread of the pair error is at most 2−2/q, strictly less than α. The same argument applies, including the identity at q=1.

If 0≤α<1, the two distinct marks 0 and 1 have the same image. For every remaining failure in [1,2), we construct a **three-mark** counterexample. For integers b>d≥1 use the marks b−d, b, b+d+1. Their successive gaps are d and d+1, so all three positive differences are distinct. Put t={αb}, u={αd}. If
$$
t<u, \qquad t+u<2-α,
$$
then, since 1≤α<2,
$$
f(b-d)+f(b+d+1)-2f(b)=\lfloor t-u\rfloor+\lfloor t+u+α\rfloor=-1+1=0.
$$
The three images are strictly increasing and form an arithmetic progression. Their endpoint sum equals the middle double.

For irrational α<2, density of the irrational rotation first gives d with 0<u<2−α and then arbitrarily large b with t<min(u,2−α−u). For rational α=p/q in lowest terms, the nonexceptional case gives p≤2q−2. Choose d with pd≡1 modulo q and b>d divisible by q; then t=0 and u=1/q<2−α. This covers all cases.

The floor and integral positive-order arguments appear in [W96FloorDilation.lean](W96FloorDilation.lean). The irrational metric reduction in [METRIC-DILATION.md](METRIC-DILATION.md) uses slopes just above 2. The classification describes the limitation on this map when the input is unrestricted; it imposes no lower bound on a map chosen for one particular Sidon sequence.
