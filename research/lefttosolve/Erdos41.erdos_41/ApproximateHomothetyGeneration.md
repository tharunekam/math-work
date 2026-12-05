# A critical integer B₃ set needs a positive proportion of new seeds under approximate dilations

Let A be a Sidon set of nonnegative integers. An integer B₃ set with at least one element is Sidon by padding pair sums. Suppose there are finitely many maps f₁,…,f_r from A to A, numbers λ_i>1, and a nondecreasing error envelope D(X) such that

    |f_i(a)−λ_i a| ≤ D(X) for a∈A, a≤X,   and D(X)=o(X).

The maps need not preserve order, be injective, follow a rounding rule, or be computable. Their errors may depend arbitrarily on the individual point. Write U for the external seeds A minus the union of all f_i(A), and A(X), U(X) for the counts through X.

**Cubic consequence.** If D(X)=o(X^(1/3)) and cX^(1/3)≤A(X)≤CX^(1/3) for all large X, then U(X)≥c'X^(1/3) for all sufficiently large X, for some c'>0. Thus even allowing arbitrary sparse additional seeds, a candidate counterexample to Erdős 41 cannot be generated this way. The upper cubic bound is automatic for B₃ sets. The same argument applies with any exponent s>0 in place of 1/3 when the corresponding two-sided and error bounds hold.

**A quantitative bound.** If U(X)+D(X)=O(1+X^s) for some 0<s<1, then A(X)=O(1+X^s). If U(X)+D(X)=o(X^s), then A(X)=o(X^s). For bounded error and finitely many external seeds there is an exact classification given below.

## Short gaps control the commutation failures

Every positive difference between two elements of a Sidon set determines its two endpoints. Indeed a−b=c−d>0 gives a+d=c+b, and unordered pair uniqueness permits only a=c and b=d. There are consequently at most 2⌊H⌋ endpoints of pairs of distinct elements of A at distance at most H, regardless of the range in which the endpoints lie.

Choose 1<ρ<min λ_i. Above a fixed threshold R every map satisfies ρa≤f_i(a)≤La for some finite L>1. The tail above R is mapped into itself. Compare f_i(f_j(y)) and f_j(f_i(y)) for y in this tail. Their leading terms λ_iλ_j y agree. If either endpoint is at most X then y≤X, both intermediate arguments are at most LX, and the endpoints differ by at most

    (2+2 max λ_i) D(LX).

Let V be all endpoints of all such noncommuting comparisons with y in the tail, taking both orders. The short-gap observation shows V(X)≤2(2+2 max λ_i)D(LX). This counts endpoints directly, so it does not require that the maps have bounded fibers.

## Sorting every generated path

Let B contain the members of U in the tail, the members of V in the tail, and the finitely many points in the tail that have some predecessor below R. Every element of the tail is obtained from some member of B by a word in the maps: when a point has a predecessor in the tail, move to that strictly smaller integer; otherwise it is an external seed or has a predecessor below R. Therefore

    B(X) ≤ O(1)+U(X)+O(D(LX)).

Among all representations of a given point by a word starting in B, choose a shortest. Attempt to sort its letters by adjacent swaps. If two adjacent maps fail to commute at the relevant intermediate point, the endpoint of this two-step segment itself belongs to V⊆B. Starting there and retaining the suffix gives a *strictly shorter* representation, impossible. Each successful swap preserves the initial and final points and the length, so the resulting word is shortest as well and the argument can be repeated. All intermediate points stay in the invariant tail. Thus every point has a representation by a sorted word.

There are binomial(k+r−1,r−1) sorted words of length k, and a word with endpoint at most X can start only at a seed at most Xρ^(−k). Taking B(t)=0 below R gives the finite inequality

    A(X) ≤ O(1) + Σ_(k≥0) binomial(k+r−1,r−1) B(Xρ^(−k)).

The constants and finite initial points can depend on the maps and A. The weighted series Σ binomial(k+r−1,r−1)ρ^(−ks) converges for every s>0. Substitution of the seed count proves the big-O estimate. For the little-o estimate divide by X^s and apply dominated convergence to the series. A bounded seed count would already give O((1+log X)^r).

For the positive lower-density conclusion, assume cX^s≤A(X)≤CX^s eventually and D(X)=o(X^s). Since B⊆A, the terms with k>K contribute at most (c/2)X^s for a fixed sufficiently large K and all large X. For k≤K, monotonicity bounds each B(Xρ^(−k)) by O(1)+U(X)+O(D(LX)). The sum of the finitely many binomial coefficients is constant. Rearranging proves U(X)≥c'X^s eventually.

## Exact conjugacy when the perturbation is bounded

Suppose D is bounded by D₀ and U is finite. The exceptional endpoint set V is finite by the short-gap observation applied globally. Increase R so that all maps commute at every point of the tail; their outputs at tail points exceed all exceptional endpoints. Define

    h(x)=lim_(k→∞) f₁^k(x)/λ₁^k.

The consecutive terms differ in absolute value by at most D₀/λ₁^(k+1), so h exists and |h(x)−x|≤D₀/(λ₁−1). Commuting f_i past f₁^k shows

    h(f_i(x)) = lim_k f_i(f₁^k(x))/λ₁^k = λ_i h(x).

Only finitely many distinct pairs of points in A have gap at most 2D₀/(λ₁−1). On a further tail h is therefore positive, injective and strictly increasing. There are finitely many tail seeds after the threshold change. Consequently h sends this tail *onto* a finite union of multiplicative semigroup orbits

    {c_j λ₁^(n₁)…λ_r^(n_r) : n_i≥0}.

Every point of every listed orbit is attained because the maps are defined on the entire tail. If s is the dimension over the rationals of the span of log λ₁,…,log λ_r, the count is O((1+log X)^s). To see this, choose a rational basis of this span and clear denominators in all the finitely many generators. The coefficient vectors then lie in a fixed rank-s lattice. Positivity of all log λ_i bounds each exponent by O(log X) for a product of size O(X), hence there are O((1+log X)^s) possible lattice vectors.

This argument restricts a specified mechanism for generating a whole integer set. It does not assert that an arbitrary Sidon or B₃ set has such maps, nor does it give the unrestricted Erdős 41 theorem.

## Square-root error threshold for a B₃ set

For a B₃ set with positive lower cubic density the preceding conclusion about external seeds holds in the larger range **D(X)=o(√X)**. In fact there is a positive constant κ, depending on the density bounds and the chosen finite family of slopes, such that it holds whenever D(X)≤κ√X for all sufficiently large X.

Let E_A(H) be the number of endpoints of distinct positive gaps at most the positive integer H in the entire infinite set. Write A(H)=|A∩[0,H]|. When A(H)>0 the finite inequality is

    E_A(H) ≤ A(2H) + 2(2H+1)/A(H).

Indeed pairs a<b with b−a≤H and a≤H have both endpoints at most 2H. For every remaining pair H<a<b, and every x∈A∩[0,H], the value x+a−b belongs to [−H,H] and determines the entire ordered triple (x,a,b). To see injectivity, equality of two signed values gives equality of the multisets {x,a,b'} and {x',a',b} by B₃. The negative summand b is strictly larger than both x and a and therefore equals b'. Cancelling it and ordering x<a and x'<a' gives x=x' and a=a'. Thus the number of high pairs times A(H) is at most 2H+1. Each contributes at most two endpoints, proving the bound. The same computation applies to every finite collection of pairs and hence to the full set.

At positive lower cubic density the right side is O(H^(2/3)). Consequently the commutator seed set satisfies V(X)=O((1+D(LX))^(2/3)). Insert this bound in the sorted-word inequality above. For o(√X) error the exceptional seed contribution is o(X^(1/3)), giving the result. At D(X)≤κ√X the normalized bound is O(κ^(2/3)), uniformly after taking a limit; the finite preliminary range contributes o(X^(1/3)). Choose K first so that the tail of the sorted-word series contributes at most cX^(1/3)/4, then choose κ sufficiently small that the first K+1 commutator terms contribute at most cX^(1/3)/4. The remaining terms force U(X)≥c'X^(1/3).

More generally, if A(X) is bounded above and below by positive multiples of X^s for 0<s≤1/3, the endpoint bound is O(H^(1−s)). The same positive external seed conclusion then holds for D(X)=o(X^(s/(1−s))). This refinement uses the full three-sum uniqueness and all the low anchors, whereas the preceding Sidon-set result used only the uniqueness of each individual positive gap.

## A growth-exponent tradeoff and the general h-sum bound

In the B₃ case suppose D(X)=O(X^β) with 0<β<1 and U(X)=X^o(1), allowing also bounded U(X). Write d₋ and d₊ for the lower and upper limits of log(max(2,A(X)))/log X. Then

    d₊ ≤ min(1/3, β(1−d₋)),   and hence   d₋ ≤ β/(1+β).

Indeed d₋≤1/3 by distinct positive triple counts. For each ε>0 and large H we have A(H)≥H^(d₋−ε) if A is nonempty, after an immaterial constant for d₋=0. The endpoint bound and A(2H)=O(1+H^(1/3)) then give E_A(H)=O(1+H^(1−d₋+ε)). Applying the sorted-word bound at H=O(1+X^β) gives d₊≤β(1−d₋+ε), and ε can decrease to zero. In particular, whenever β<1/2 there is an actual polynomial loss in the lower growth exponent, without a regular variation or positive lower-density hypothesis.

The square-root scale also has a general finite h-sum explanation. For an integer B_h set with h≥2 put k=h−2. Select k low anchors, as an unordered multiset with repetitions, from A∩[0,H]. With every high pair H<a<b, b−a≤H, form the signed integer

    (sum of the k anchors) + a − b.

All these integers lie in [−H,kH]. Equality of two values yields equality of two h-term multisets by moving the negative entries to opposite sides. The largest own endpoint b cannot equal its own positive terms and therefore must equal the other negative endpoint. After canceling b, the remaining high endpoint is distinguished from every low anchor by the cutoff H. Thus the high pair and the full anchor multiset are determined. For A(H)>0 this gives

    E_A(H) ≤ A(2H) + 2((k+1)H+1)/binomial(A(H)+k−1,k).

For k=0 the denominator is one and the signed integer is a−b. With two-sided critical growth A(H) comparable to H^(1/h), the bound is O(H^(2/h)). The entire sorted-word argument applies unchanged to B_h sets, since pair uniqueness follows from h-sum uniqueness by padding. With D(X)=o(√X), the commutation seed cost is o(X^(1/h)), and the external seeds have positive lower h-root density. This explains why the square-root error threshold is independent of h under critical size normalization.
