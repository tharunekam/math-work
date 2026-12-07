# The entropy of the unordered h-site symbol counts bounds moving dilates

Let finite integer B_h rows have N→∞ sites in intervals of length V≤D N^h for fixed D. Suppose 1−o(1) of their sites can be matched to distinct sites of the same row with p x−q y in a moving palette of s labels, p>q>0. Equivalently it suffices that the total number of such records is N−o(N), by the bounded overlap of labels. The palette positions may depend arbitrarily on N. Let R=p/q. Write M(h,s) for the entropy in natural logarithms of the multinomial counts of h independent uniform draws on s symbols. Then
```
log R ≤ M(h,s).
```
For h≥2,s≥2 one has M(h,s)<log binom(s+h−1,h). At cubic order the explicit threshold is
```
R ≤ s³ / ( 3^[3(s−1)/s²] · 6^[(s−1)(s−2)/s²] ).
```
In particular two moving labels have threshold 3.50953070…, and three have threshold 8.71686715…. Thus for h=3 two labels cannot nearly cover at integer dilation 4, and three cannot nearly cover at dilation 9. The earlier one-site argument in [DilateMatchingPrice.md](DilateMatchingPrice.md) gave the weaker R≤s^h.

## The unordered labels of independent paths

Complete the partial injection to a permutation of the N sites. Label genuine edges by the indices of their palette entries, and artificial edges arbitrarily. For a uniform root this gives a stationary bi-infinite symbolic sequence. Extract a subsequential limit with law π; the common symbol marginal is denoted by u. Take h independent copies of the symbolic sequence, which amounts at finite N to h independent uniformly sampled sources allowing repetitions. At time i record just the s counts Y_i of the symbols amongst the h copies. The stationary unordered-count process Y satisfies the stronger cylinder bound
```
P(Y_0=y_0,…,Y_(j−1)=y_(j−1)) ≤ h h! D R^(−j)
```
for every specified block and length j. Indeed except on o(1) of samples all h paths are genuine for the fixed j. Their source sum X and terminal sum Z satisfy p^j X−q^j Z=c, where c is determined by the counts at each time and the actual numerical labels on this finite row. The terminal sum fits in an interval of length hV. All initial sums therefore fit in an interval of length hV R^(−j). Each particular integer initial sum occurs for at most h! of the N^h ordered source tuples, precisely by B_h. The fixed-block probability before passing to the limit is at most h!(hV R^(−j)+1)/N^h+o(1). The same proof works for any family of words whose numerical composites coincide on each of the rows.

The entropy of a length-j Y-block is at least j log R−log(h h! D), by the maximum-atom bound. Subadditivity and stationarity imply log R≤H(Y_0)=H(Multinomial(h,u)). If the original symbol process happens to be independent in time, Y is iid as well and the stronger bound R≤1/max_y P(Multinomial(h,u)=y) follows by repeating its heaviest atom for j steps. These conclusions hold on the same finite sequence without assuming lower cubic density at every earlier prefix.

## Optimizing the marginal distribution

For a fixed total mass of any two symbol probabilities u_i,u_j, condition the count vector on its counts in the other colors and on the number m allocated to those two. This conditioned m is independent of the split, and the remaining entropy is the expectation of H(Binomial(m,t)), t=u_i/(u_i+u_j). This is greatest at t=1/2. For completeness, its strict concavity for m≥2 follows by twice differentiating
```
H(Bin(m,t))=m H(Bernoulli(t))−E log binom(m,K),   K∼Bin(m,t).
```
The second derivative of a binomial average E f(K) is m(m−1) E Δ²f(J) for J∼Bin(m−2,t), by differentiating its finite polynomial twice. For f(k)=log binom(m,k) its negative second difference is log(1+1/(k+1))+log(1+1/(m−k−1)). Bound each logarithm above by its positive argument and use E[1/(J+1)]=(1−(1−t)^(m−1))/((m−1)t), and its reflected version. This gives a strict upper bound of zero for H'' at 0<t<1. The cases m=0,1 are immediate. Pair averaging thus makes entropy largest at the uniform symbol law, including boundary probabilities by continuity. The multinomial count atoms are not all equal when h,s≥2 (a pure count and a split count have distinct probabilities at the uniform law), giving the strict support-size improvement. For h=3 the frequency of exactly two equal symbols is 3(s−1)/s², the frequency of all distinct is (s−1)(s−2)/s², and the corresponding ordered-to-unordered multiplicities are 3 and 6. This gives the stated formula.
