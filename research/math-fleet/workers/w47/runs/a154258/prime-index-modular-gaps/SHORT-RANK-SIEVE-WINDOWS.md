# Distinct rough Sun residuals in arbitrarily short prescribed windows

Let H(n) be any positive function of the natural numbers with H(n)→∞ and H(n)≤n/2 for all sufficiently large n. There exists a fixed infinite set of primes B and an absolute c>0 such that for every sufficiently large integer n, at least c(log H(n))² **distinct positive odd integers** in [n−H(n),n] have the form

    n−F_s−F_t²,     s,t≥2,

and are divisible by no prime in B. Among those residuals one can choose at least c log H(n) whose ordinary indices are pairwise distinct and whose squared indices are pairwise distinct. The set B may depend on the prescribed function H. Alternatively a single explicit growth rule for B works simultaneously with every fixed iterated logarithmic H, as described below. Arbitrarily slowly divergent windows require a sufficiently sparse fixed set of primes; none of these statements asserts primality of each surviving integer.

## Dependence on the height and the index interval

Choose ℓ₁,ℓ₂,… prime with ℓ₁≥7, ℓ_(i+1)≥ℓ_i³. Select any prime b_i|F_(2ℓ_i). Distinct blocks have disjoint prime factors. Write W(Y)=#{i:ℓ_i≤Y}. For fixed target n, squared index t, ordinary starting index a, and J consecutive values of j, suppose the residuals D(j)=n−F_(a+12j)−F_t² have absolute value at most n. Define A(a,t,n)=∏(1−u_i/ℓ_i), where u_i counts the j modulo ℓ_i for which b_i|D(j). The local quadratic and rank argument in `INDEPENDENT-RANK-BLOCKS.md` gives u_i≤2. It also gives ℓ_i≤b_i², since the ℓ_i distinct Fibonacci states belong to the field square of size b_i². The value of the product does not change if the interval of j is translated: a translation merely permutes each forbidden set.

The absolute error in replacing the number of surviving j by JA(a,t,n) is

    O(log(2J)+W(n²)+1),

uniformly in n,t,a and the starting index of the interval. To prove this, apply ordinary inclusion–exclusion to the k rank blocks of index at most J. For each choice of one forbidden residue in each member of any subset, CRT gives exactly one congruence class of the product period. Its count differs by ≤1 from interval length divided by that period. The total error is ≤∏_(i≤k)(1+u_i)≤3^k≪log(2J) by cubic growth. The first omitted rank exceeds J and the sum of reciprocals of all omitted ranks is ≤2/J. The product tail influences the predicted number by O(1). For actual residuals, at most W(n²) further blocks can divide any nonzero value, because ℓ_i≤b_i²≤n². Each meets at most 2(J/ℓ_i+1) interval positions, so the total further loss is O(1+W(n²)). At most one residual in an interval is zero, since F_(a+12j) strictly increases.

The product has the uniform lower bound A₀=∏(1−2/ℓ_i)>0. This bound can be chosen absolute here: cubic growth and ℓ₁≥7 imply Σ_i 2/ℓ_i≤2/7+2/(7³−1)<0.30, using the geometric majorant for all terms after ℓ₁. Hence A₀>0.70.

## A separated rectangle of indices

Put K=floor(log₂ H(n)/24) and J=K−floor(K/2). Range t over 2,…,K. For each t choose a=3 or a=4 to make D(j) odd, since F_s is even exactly for 3|s. Use floor(K/2)≤j<K. The shift satisfies

    F_(a+12j)+F_t² ≤ 16√H(n)+H(n)^(1/12) ≤ H(n)

for sufficiently large H(n), from F_m≤2^m. The residuals are positive and have height at most n. If W(n²)=o(log H(n)), every row t has at least A₀J/2 admissible choices once n is large enough, uniformly in that row.

All residuals from different admissible pairs are distinct. The smallest s in the rectangle is at least 3+12 floor(K/2), hence s−1≥2K+1 for K≥3. The gap between successive ordinary Fibonacci values is F_(s+1)−F_s=F_(s−1). Furthermore F_(2K+1)=F_(K+1)²+F_K²>F_K². So the intervals [F_s,F_s+F_K²] for different s in the rectangle are disjoint, even when the ordinary choices from two rows differ by only one index. At fixed s the squared sums increase strictly for t≥2. Counting the K−1 rows gives the stated quadratic lower bound.

For pairwise-distinct indices, use each t at most once and choose an ordinary s not previously used. Every row offers at least A₀J/2 possibilities. The first floor(A₀J/2) rows therefore admit the required greedy choices. The resulting primes-to-B residuals are again all distinct by the preceding separation.

## Choosing the infinite family

Given H(n)→∞, choose thresholds N_i such that log H(n)≥i² for every n≥N_i. Recursively choose any prime

    ℓ_i ≥ max(7, N_i², ℓ_(i−1)³)

with the last term omitted for i=1. If ℓ_i≤n² then n≥N_i, so W(n²)≤√(log H(n)). Consequently the rectangle estimate applies for every large n with the same fixed infinite prime set B={b_i}. Taking the least prime factor of F_(2ℓ_i) is one definite choice and existence suffices.

A separate fixed family with ℓ_(i+1)≥exp(ℓ_i) has W(n²)=O(log* n), where log* is the number of applications of the natural logarithm needed to reach a value ≤1. This single family works whenever log H(n)/log* n→∞, in particular for every fixed iterated logarithm and each positive power of such a function. For the simpler cubic-growth family, H(n)=n^ε for any fixed ε>0 already gives the conclusion because W(n²)=O(log log n).

## Finite verification of the infinite-family conclusion

`node infinite-rank-grid.mjs` reproduces `infinite-rank-grid-results.json` using exact integers. As in the preceding note, use explicit rank factors (7,13), (359,719), (46268329,92536657), with every subsequent prime index >2^100000. The largest sample target is 2^44000+287, so n²<2^100000, ruling out every subsequent selected prime. In that example H=2^3840, the 159 rows provide 12,081 different positive odd residuals, each row has at least 67 options, and the greedy procedure finds a matching of 133 pairs. The checker compares the actual integer values across every pair, verifies target parity and the window, and directly tests all three relevant prime divisors.
