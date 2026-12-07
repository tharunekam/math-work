# Growing gaps around rational index slopes

For T(n)=n(n+1)/2 let Δ(n) be the distance from the ordinary decimal difference D(T(n)) to the nearest triangular number. Let a be a fixed positive rational such that A=a²/2 has a nonterminating decimal. Apply the adjacent absolute-difference map to the infinite significant digits of A, assigning every edge the place value of the lower of its two input digits. Denote the resulting rational by K.

**Theorem.** Suppose K>0 and 8K is not the square of a rational. For every fixed C>0, 0≤δ<1/3 and ε>0, the interval |n−a·10^k|≤C·10^(δk) contains only indices with Δ(n)>10^((1−δ−ε)k), for all sufficiently large k. The bound is uniform in the integer n and the threshold is ineffective. The [terminating-slope result](MOVING-INTERVALS.md) gives the same conclusion for every positive terminating decimal a.

For example, a=5/3 gives A=25/18=1.38888…, whose difference digits give K=0.25. Thus 8K=2. In the band |n−(5/3)10^k|≤10^(k/4), every digit difference misses every triangular value by more than 10^((3/4−ε)k) eventually.

The [W125 certificate](https://github.com/tharunekam/math-work/blob/7a4d101173e61cdce0f4cb9c6813b743913f86b4/research/math-fleet/workers/w125/polynomial/spectrum/README.md) supplies this nonsquare condition for all 2,711,049 nonterminating normalized slopes with reduced denominator at most 1000 other than 4/3, 10/3 and 20/3. These three give K=0. The growing-band conclusion for the other slopes follows from that finite certificate and the following argument.

## Decimal differences at a rational center

At a fixed nonterminating rational r of denominator Q, the infinite decimal difference map is pointwise Lipschitz. Match the scales of the leading digit in a neighborhood of r. If the first different digit of x is at place 10^(−j), a decimal boundary with denominator dividing 10^j separates x and r when j≥0. Its distance from r is at least 1/(Q10^j). The entire difference-digit tail starting at that place has size O(10^(−j)). This proves |Φ(x)−Φ(r)|≤C_r|x−r|. A fixed rescaling handles significant digits above the units. The same argument works for k-digit fractional blocks with a prescribed preceding digit d, when the associated infinite map Φ_d retains its leading zeros. At terminating rationals each side has a rational limiting edge value and the same one-sided estimate: use the expansion ending in zeros on the right and nines on the left. If x is itself a decimal endpoint, take the representation ending in zeros. Equality x=r uses r's zero expansion. The one-sided assertions at 0 and 1 mean only the available side. These facts also follow by bounding the distance to the first separating decimal gridpoint different from r on the chosen side.

If U is a positive integer of the appropriate scale and X=10^k, scaling back the padded significant-digit transform of U/X gives D(U) plus (U mod 10)/10. The latter is the extra edge leading into the infinite zero tail. For any k-digit fractional block W padded at the left and preceded by d, XΦ_d(W/X) likewise equals the k-digit integer of its differences plus (W mod 10)/10.

## The two significant blocks

Write n=aX+t, M=T(n), U=floor(M/X) and W=M mod X. Here t is rational of uniformly bounded denominator and can have either sign. Then

    M = A X² + a(t+1/2)X + t(t+1)/2.

For t=O(X^δ) the upper scaled block is U/X=A+O((1+|t|)/X). The pointwise bound at A gives D(U)=KX+O(1+|t|). The fraction W/X differs, before reducing modulo one, from

    σ = fractional_part(AX+a(t+1/2))

by t(t+1)/(2X). The possible σ form a finite rational set: a and A are fixed rational numbers, and t=n−aX. For large X, W/X is within O((1+t²)/X) of one of these values on a specified side, also allowing the endpoint 1 when the perturbation wraps around 0. This includes a negative perturbation when −1<t<0. Taking d=U mod 10, the preceding fractional-block estimate gives the actual appended difference value as K'X+O(1+t²), where K' belongs to a fixed finite set of rational one-sided limits.

Consequently there is an exact equality

    D(M)=K X²+B X+V,     B=O(1+|t|),     V=O(1+t²),

in which the denominators of B and V are uniformly bounded. Indeed B=D(U)−KX+K' and V is the actual lower difference block minus K'X. Both difference blocks used in those definitions are ordinary integers.

## The Diophantine step

Write β=√(8K) and choose one positive integer q clearing all denominators in B/(2K). Then p=qB/(2K) is an integer with |p|≪X^δ. The exact decomposition gives

    sqrt(8D(M)+1)=β(X+p/q)+O(X^(2δ−1)).

For p≠0 apply the real and 2-adic and 5-adic linear forms from [the terminating-slope proof](MOVING-INTERVALS.md) to the integer vector (qy,qX,p), y=2j+1. The real small form is qy−β(qX+p). An error Δ(n)≤X^(1−δ−ε) would make the product at all three places O(X^(−ε)+X^(3δ−1)). A rational linear relation on an infinite subsequence would imply a₁β+a₂=0, hence a₁=a₂=0 and then a₃p=0. For p=0 the two-dimensional version on (y,X), with real forms y−βX and X and finite-place coordinate forms, gives the same contradiction. This proves the conclusion.

[Schlickewei's S-adic Subspace Theorem in integer coordinates, Theorem 2.3](https://www.numdam.org/item/AST_2008__317__1_0.pdf). The result concerns exclusion of exact A087597 indices in specified bands. It does not decide infinitude of the full set.