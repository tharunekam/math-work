# Large minimum Fibonacci shifts in represented integers

Let an admissible shift be c = F_s + F_t² with s,t > 1 and at least one of F_s,F_t odd. For an integer n having a Sun representation, write m(n) for the least admissible shift leaving an odd prime n−c.

**Theorem.** For every sufficiently large X there are consecutive odd primes p<q≤X, with g=q−p, for which the whole interval [p+⌈g/6⌉,q] has the following properties.

1. Every admissible representation of every integer in this interval uses a shift of size at least g/6.
2. In this same interval there are at least a positive constant times log g distinct represented integers of each parity. Each of these satisfies the exact equality m(n)=n−p.
3. The gap can be taken to have size at least a positive constant times
   L(X) = log X · log₂ X · log₄ X / log₃ X,
   where subscripts here denote iterated natural logarithms.

Consequently, along represented integers of either parity the ratio m(n)/log n is unbounded. A search allowing arbitrary admissible indices but cutting off the **value** of the Fibonacci shift at any fixed multiple of log n will miss genuinely represented inputs at arbitrarily large heights. The assertions allow other integers in these intervals to remain undecided.

## Proof

Take a gap between consecutive primes below X of the length supplied by Ford, Green, Konyagin, Maynard and Tao. Because this lower bound grows without bound, both endpoints can be taken odd. For p<n≤q and any representation n=r+c with r prime and c positive, r<n≤q. Consecutiveness implies r≤p. Consequently c≥n−p. In particular, if an admissible c places p+c at most q, then the representation using p attains the least possible shift. The kernel lemma in GapTransfer.lean proves this comparison for any predicate in place of primality.

To produce witnesses of both parities, take the largest index i with F_i≤g/2. For large g we have F_i>g/4 since F_{i+1}≤2F_i. If F_i is odd choose s=i. If F_i is even take s=i−1. Two successive Fibonacci numbers cannot both be even. In the even case, g/2<F_{i+1}=F_i+F_{i−1}≤3F_{i−1}, because F_i≤2F_{i−1}. In both cases F_s is odd and g/6<F_s≤g/2. FibonacciGap.lean proves this bound for every integer g≥4, and proves the resulting family of least shifts for every t with 2F_t²≤g. Its Fibonacci values are linked to Mathlib by the theorem A154258.Bits.Core.fibPair_eq in CoreMathlib.lean.

For each t≥3 with F_t²≤g/2, set n=p+F_s+F_t². Then p+g/6<n≤q, and the representation is admissible because F_s is odd. The resulting m(n) equals F_s+F_t² by the gap argument. Different t give different n. Since p and F_s are both odd, the parity of n equals that of F_t. The Fibonacci recurrence gives F_t even precisely when 3 divides t. Also F_t≤2^t, so every t from 3 through ⌊log(g/2)/(2 log 2)⌋ works. Each parity occurs at least a positive constant times log g in this range, for sufficiently large g.

Finally, n≤X and m(n)>g/6. The ratio L(X)/log X tends to infinity. This proves the divergence assertion separately on the two parities.

The finite gap comparison is elementary. The quantitative lower bound for the magnitude of the gap uses Theorem 1 of K. Ford, B. Green, S. Konyagin, J. Maynard and T. Tao, *Long gaps between primes*, Journal of the American Mathematical Society 31 (2018), 65–105. [Paper and theorem](https://arxiv.org/abs/1412.5029)
