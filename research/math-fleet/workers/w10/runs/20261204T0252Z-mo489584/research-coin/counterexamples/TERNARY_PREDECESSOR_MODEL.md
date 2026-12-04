# A sparse system with unique ternary predecessors and exact fixed-coin extensions

The following explicit infinite system tests a proposed shortcut in the eventual H=3 case. It has unbounded shortest lengths and fails global uniqueness. It reproduces both the predecessor normal form and a stronger fixed-coin extension property than the one proved for hypothetical bounded systems.

Take the five coins P={1,2,4,8,16} and adjoin, for every n≥2, the two coins (7·3ⁿ−1)/2 and (13·3ⁿ−1)/2. The beginning of S is 1,2,4,8,16,31,58,94,175. Every coin has a successor at most twice its size, and consecutive gaps tend to infinity. Indeed 31≤2·16; within the tail use 13·3ⁿ−1≤2(7·3ⁿ−1) and 21·3ⁿ−1≤2(13·3ⁿ−1).

## Positive differences

The tail is Sidon. Under w(x)=2x+1 its weights are 7·3ⁿ and 13·3ⁿ. A positive difference of weights at the same level is 6·3ⁿ, whose unit after removing its 3-power is 2. A difference between levels is 3ʲ(u·3ᵏ−v), where k≥1, u,v∈{7,13}; the bracket is a 3-adic unit at least 8. If two such normalized differences coincide, u·3ᵏ−u′·3ᵏ′=v−v′∈{−6,0,6}. When k,k′≥2 divisibility by 9 forces zero. If one exponent is 1 and the other exceeds 1, the absolute difference on the left is at least 9·7−3·13=24. If both equal 1, then only u=u′ and v=v′ work. This proves uniqueness of tail-tail differences and therefore all unordered two-term sums within the tail.

Differences within P are unique by factoring out the smaller power of 2, and at most 15. The smallest tail gap is 27, so two distinct tail-minus-prefix pairs cannot have the same positive difference. No difference occurs both within P and within the tail. Every positive coin difference in the whole system consequently has multiplicity at most two.

## Every sufficiently large coin has a unique rank-three predecessor

For a large coin a of weight u·3ⁿ, let b be the coin of weight u·3ⁿ⁻¹. Then a−1=3b. Any representation a−1=y₁+⋯+yₖ, 1≤k≤3, obeys

    w(a) = w(y₁)+⋯+w(yₖ)+(3−k).

The following elementary limit argument will be used twice. If there were infinitely many exceptions as a→∞, pass to a subsequence on which k and each bounded summand are constant and every other summand tends to infinity. The weights of every divergent summand vanish modulo every fixed power of 3 eventually. Thus the sum of the constant weights plus 3−k would be divisible by every power of 3; being fixed and nonnegative, it must vanish. Consequently k=3 and every summand diverges.

Now consider three tail weights with sum u·3ⁿ. Write j for the least of their exponents. One has j<n by size, and each unit is 1 modulo 3. Therefore exactly three terms have exponent j. Their unit sum belongs to {21,27,33,39}. It can equal u·3ⁿ⁻ʲ only when n=j+1, and then 21 requires three 7s while 39 requires three 13s. This proves that {b,b,b} is the unique shortest multiset of a−1 for every sufficiently large coin a. In particular every constituent tends to infinity.

## Every fixed coin extends every sufficiently large pair uniquely

Fix c∈S. For all sufficiently large a,b∈S, the unique shortest multiset of a+b+c is {a,b,c}. To prove uniformity, suppose counterexamples existed with min(a,b)→∞ and take competing multisets of size k≤3. Write their weights as

    sumᵢ w(yᵢ) = w(a)+w(b)+2c+k−2.

The constant weights in the limit above must sum to 2c+k−2. At least one summand diverges. If k=1 there are no constant weights and 2c−1>0. If k=2 there is at most one constant weight, and it cannot be the positive even integer 2c. If k=3 the sum of the constant weights is w(c), a positive odd integer; it cannot be the sum of two odd weights. Thus the only constant coin is c. The remaining tail pair equals {a,b} by the Sidon property. This contradicts the existence of an alternative. The same argument at k=1 shows that all sufficiently large pairs a,b have a+b outside S.

## Exactly where the rank-three bound matters

For every sufficiently large tail coin a, the amount a+7 has at least the two distinct four-coin representations {a,1,2,4} and {b,b,b,8}, with b=(a−1)/3. It has no representation of size ≤3. Indeed, for k≤3 its constant weights would have to sum to 13+k, with at most k−1 constants. For k=1 the required sum is 14 with no constants. For k=2 it is 15, which would require the nonexistent coin 7. For k=3 it is 16, which is neither a single odd weight nor a sum of two elements of the list of weights less than 16, namely 3,5,9. These tie totals directly disprove global UniqueSSR in this model. Since |S∩[1,X]|=O(log X), no fixed number of coins can represent all integers.

The predecessor decomposition and the uniform fixed-coin extensions alone therefore leave a consistent alternative at a+7: two shortest representations of length four. The original global hypotheses require a third representation with at most three coins. Any argument excluding H=3 must use that requirement or another global restriction.

One unconditional consequence in a hypothetical actual H=3 system is that many high predecessors must have at least two distinct constituents. Call a coin exceptional if it is among the finitely many coins before the predecessor ceiling stabilizes, or its predecessor is not three copies of one coin. All other coins have the unique parent b=(a−1)/3, and each parent has at most one such child. Each exceptional seed generates at most O(log X) coins up to X by iterating b↦3b+1. If globally all ranks are bounded by 3, counting triples gives |S∩[1,X]|≫X^(1/3). Hence the number of exceptional coins up to X is ≫X^(1/3)/log X. In particular the all-repeated case cannot account for the full tail. At most one summand of any sufficiently large predecessor may lie below any prescribed fixed bound: if b₁,b₂ are bounded, a−b₃=1+b₁+b₂ is one of finitely many positive differences, each occurring at most twice.
