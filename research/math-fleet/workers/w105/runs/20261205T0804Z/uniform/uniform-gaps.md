# Uniform gaps in Sun’s set of represented integers

Let `S_p={4^a p^(2b) : a,b≥0}` for p equal to 3 or 5, and let D be the integers of the form x²+y²+u+v, with x,y nonnegative integers, u in S₃ and v in S₅. For integers n≥2 put g(n)=n−max(D∩[2,n]). All logarithms below are natural.

**Uniform consequence.** There is an absolute C such that, for every n≥2,

$$
g(n)\le C\frac{n^{1/4}}{(\log(2n))^{0.31}}.
$$

An elementary argument also gives an absolute bound of order n^(1/4)/(log log n)² for large n. Both statements concern the distance to a represented integer. No positive power saving in n is possible if the two free square locations are fixed by the greedy procedure below, even if the two restricted squares are then selected jointly.

## Reserving positive summands

Put x=⌊√(n−2)⌋, k=n−2−x² and y=⌊√k⌋. This gives k≤2x, k−y²≤2y and hence

$$
2\le R=n-x^2-y^2\le 2+2\sqrt2\,n^{1/4}.
$$

Take u=max(S₃∩[1,R−1]), then v=max(S₅∩[1,R−u]). Each set contains 1, including at n=2. The constructed error e=R−u−v is nonnegative, and g(n)≤e. This reservation also covers perfect squares and zero remainders without any exceptional convention.

## A one-sided net for square-smooth numbers

Write hₚ(T)=T−max(Sₚ∩[1,T]) for real T≥1 and α=log 2/log p. For large T put t=log T/log(p²) and N=⌊t/(2α)⌋. The exponents 0≤a≤N leave t−aα≥0, so b=⌊t−aα⌋ is admissible. Choosing a for which aα mod 1 immediately precedes t mod 1 gives

$$
0\le\log T-\log(4^a p^{2b})\le \log(p^2)\times
\bigl(\text{largest circular gap of }\{a\alpha:0\le a\le N\}\bigr).
$$

For a continued-fraction convergent m/q to α, take q≤N<q′, with q′ the next denominator. The q residues a m/q for 0≤a<q give the grid with mesh 1/q. Each aα differs from its corresponding grid point by less than 1/q′≤1/q on the circle. Thus every open arc longer than 3/q contains one of the aα, and hₚ(T)≪ₚT/q follows from 1−exp(−s)≤s.

There is an elementary estimate on q. The positive integers 2^q and p^m differ by at least 1. The mean-value theorem for the logarithm gives |q log 2−m log p|≥1/max(2^q,p^m)≫ₚ2^(−q), since m/q is a convergent and |m−qα|≤1. Together with |qα−m|<1/q′ this yields q′≪ₚ2^q and q≫ₚlog N. Consequently hₚ(T)≪ₚT/log log T, uniformly for large T.

More generally, a lower bound ‖qα‖≥c q^(−ρ) gives q′<c⁻¹q^ρ, whence q≫N^(1/ρ). Thus hₚ(T)≪ₚ T/(log T)^(1/ρ). For p=3, take ρ=4.12 by Fan–Queffélec–Queffélec, Theorem 2.1, which records the estimate of Wu and Wang. For p=5, take ρ=14.57 by Luchin–Salikhov–Zolotukhina, Theorem 1, which bounds integer linear forms in 1, log 2, log 3 and log 5 with exponent 14.5640221. Apply their estimate to q log 2−m log 5, with m nearest to qα. Here the coefficient height is comparable to q, and finitely many small q change only the constant. [Fan–Queffélec–Queffélec, Theorem 2.1](https://ems.press/content/serial-article-files/47663#page=11) · [Luchin–Salikhov–Zolotukhina, Theorem 1](https://www.mathnet.ru/eng/cheb846)

Tijdeman’s general upper gap theorem for integers of the form 2^a p^b also suffices for a positive logarithmic exponent. Languasco, Luca, Moree and Togbé give fully explicit exponents and constants in Theorem 1.3 for the unsquared sequence. Squaring multiplies relative gaps by a bounded factor for consecutive sufficiently large terms. The estimates above use stronger bounds specific to these two pairs of primes. [Languasco–Luca–Moree–Togbé, Theorems 1.1 and 1.3](https://doi.org/10.1007/s12188-025-00293-9)

## Combining the gains

Write η₃=1/4.12 and η₅=1/14.57. The first smooth selection leaves L=R−u=1+h₃(R−1)≪R/(log R)^η₃ for large R. If L≤√R, then e≤√R, which is already smaller than R/(log R)^(η₃+η₅). Otherwise log L≥(log R)/2 and e=h₅(L)≪R/(log R)^(η₃+η₅). Since R↦R/(log R)^η is eventually increasing and R≪n^(1/4), constants absorb all small arguments, giving the claim. The two exponents add to 0.3113526… . The same split proves the elementary double-logarithmic bound, since log log L=log log R+O(1) for L>√R.

The same order bounds forward gaps. For large n apply the downward estimate at n+⌈K n^(1/4)/(log n)^0.31⌉ with K sufficiently large. Its constructed represented integer is then at least n. This also bounds the gaps between consecutive members of D.

## How far the strategy can go

Every R≥2 occurs exactly as the residual for n_R=R⁴+R²+R. The reserved-square choices give x=R², y=R, so n_R is comparable to R⁴. This permits independent worst-case choices for the smooth-sum stage.

For any fixed p∈{3,5}, the number of Sₚ terms in [X/2,2X] is O(log X). There are O(log X) choices of b, and each admits O(1) exponents a because the interval has fixed multiplicative width. Likewise [Y,2X] contains O(log X·(1+log(X/Y))) terms. At least one summand of a sum in [X,2X] belongs to [X/2,2X].

Set Y=cX/log X for sufficiently small fixed c. All sums whose smaller summand is less than Y lie in O(log X) intervals of length Y, starting at the larger summands. These intervals together cover at most X/4 of [X,2X]. The remaining sums have both summands at least Y, so there are O((log X)² log log X) of them. After removing these points and the previous intervals, some component has length ≫X/((log X)² log log X). Choose an integer R near its upper endpoint, strictly inside. No sum u+v lies between the lower endpoint and R. Therefore, for infinitely many inputs n_R, every choice of smooth summands fitting below R with the greedy free squares has error

$$
\gg \frac{n_R^{1/4}}{(\log n_R)^2\log\log n_R}.
$$

For the prescribed sequential choice of u and v there is an even simpler lower bound ≫n_R^(1/4)/(log n_R)². Among the O(log X) first smooth values in [X,2X], pigeonhole gives an interval of length L≫X/log X in which u=max(S₃∩[1,R−1]) stays constant as R varies. One may take a full gap between consecutive first smooth values in [X/4,8X] of length at least L containing such an interval, since powers of 4 alone keep the bounding values within these limits. Write its endpoints U<U′ and its length L′=U′−U. For integers R with L′/2≤R−U≤L′, the reserved first value is U. The O(log X) second smooth terms in [L′/2,L′] leave a one-sided gap ≫L′/log X for some integer R−U in that interval. This argument concerns the fixed free squares. Other choices of x,y at the same input may give smaller error, including zero.

## Prior work and scope

The 54 Markdown files in W25’s Sun directory at commit 3edfc5fa0fd32a3a91737c693cbc435a32b6f35b yielded no matches for the smooth-gap theorem, Bambah–Chowla or greedy square approximation. W25’s “pointwise gap” concerns exact positivity at a fixed input through signed divisor sums and lower-tail estimates. The gap studied here instead measures the distance to another represented input. Shiu records the classical O(n^(1/4)) result for gaps between ordinary sums of two squares. The present logarithmic improvement uses the two extra allowable coordinates. No stronger published uniform bound specific to this four-square set surfaced in the source search. The search does not establish novelty. The greedy lower bound leaves open improvements that vary the two free squares with the smooth coordinates. [W25’s pointwise note](https://github.com/tharunekam/math-work/blob/3edfc5fa0fd32a3a91737c693cbc435a32b6f35b/research/lefttosolve/OeisA308734.conjecture/analytic/pointwise-gap.md) · [Shiu on Bambah–Chowla](https://math.colgate.edu/~integers/t48/t48.pdf) · [Sun’s original conjecture and prize](https://oeis.org/A308734)

## Necessary motion on explicitly represented inputs

A stronger obstruction applies to exact repair. For integers R≥9 with R≡2 modulo 4, put

$$
n_R=2+(3R^2+4R+1)^2+(4R^2-3R)^2
    =25R^4+31R^2+8R+3 .
$$

These integers belong to D using u=v=1, and n_R≡7 modulo 8. The reserved greedy centers are x₀=5R²+3 and y₀=R+3. In fact n_R−2−x₀²=R²+8R−8 lies below 2x₀+1 and between (R+3)² and (R+4)², with a strict upper endpoint.

For infinitely many of these inputs, every exact representation has distance at least c n_R^(1/4)/(log n_R)² from the two greedy free roots, measured by maximum coordinate displacement and allowing either assignment of the free roots. Write the candidate roots as x₀−i,y₀−j. The corresponding required smooth sum equals

$$
P_{i,j}(R)=10iR^2+(2+2j)R-15+6i-i^2+6j-j^2.
$$

The squares modulo 8 are 0,1,4. A smooth sum eligible for a representation of 7 modulo 8 therefore belongs to one of three families, namely 9^b+25^d, 4·9^b+25^d and 9^b+4·25^d. These correspond to residues 2 or 5. For fixed K, only O_K(1+log Y) values of these families lie in [Y,KY] for Y≥2. The larger summand lies in [Y/2,KY], allowing O_K(1) exponents of its fixed base, and the other exponent has O_K(1+log Y) possibilities.

Fix X≤R≤2X and |i|,|j|≤L, where L=o(X). For i≥1, all P_{i,j}(R) lie in the same [c iX²,C iX²], with constants independent of i,j,X. The terms other than 10iR² have size O(X(L+1)+L²)=o(X²). The same estimate excludes i≤−1. For i=0,j≥0, P lies in [c(j+1)X,C(j+1)X] since |−15+6j−j²|≪(j+1)(L+1). For i=0,j≤−1 the polynomial is negative. In particular the unique constant polynomial P₀,₋₁=−22 cannot occur.

For each fixed i≥1 there are O(log X) possible smooth offsets s in its size range, uniformly for i≤L≤X. Collect every j for this same i and s at once. Since

$$
|P_{i,j}(R)-P_{i,0}(R)|=|2jR+6j-j^2|\ll LX,
$$

every R that works for some j lies in the inverse image under P_{i,0} of [s−C LX,s+C LX]. On [X,2X] the derivative of P_{i,0} is 20iR+2≥20iX. This inverse image is an interval of length O(L/i) and contains O(1+L/i) integers. Summing O((1+L/i)log X) over 1≤i≤L yields O(L log X log(2L)) possible R. The i=0 branch also contributes only O(L log X), since each fixed j≥0 gives O(log X) offsets from its individual size range and a nonconstant linear polynomial takes every such value at most once.

The progression R≡2 modulo 4 has X/4+O(1) members. Taking L=⌊c₀X/(log X)²⌋ for a sufficiently small fixed c₀ leaves admissible R in every sufficiently large dyadic interval. Since n_R is comparable to R⁴, this proves the stated displacement. Signed roots can be replaced by their absolute values since each center is positive. The argument applies to either assignment of the two unrestricted terms. W25’s residual-size analysis also uses the sparseness of the three primitive offset families, at the level of distance from n to a smooth offset alone. Here the monotonicity estimate controls all perturbations of the two greedy free coordinates on already represented inputs. [W25’s size-of-residual argument](https://github.com/tharunekam/math-work/blob/3edfc5fa0fd32a3a91737c693cbc435a32b6f35b/research/lefttosolve/OeisA308734.conjecture/analytic/pointwise-gap.md#size-of-the-residual)
