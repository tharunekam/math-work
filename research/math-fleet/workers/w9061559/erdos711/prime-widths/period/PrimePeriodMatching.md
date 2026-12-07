# The distribution of the matching width for prime rows

Let n tend to infinity through integers. Choose X uniformly modulo the product of the primes at most n. Let W be the least H such that the interval (X,X+H] contains distinct representatives divisible by each prime p≤n. Equivalently, W is sampled over its full natural period. All logarithms are natural.

**Theorem (written proof).** Set S = n^(2/3)(log n)^(2/3). For each fixed t≥0,
  
    Pr(W ≤ floor(2n − t S)) → exp(−t³/24).

Thus (2n−W)/S converges in distribution to a nonnegative Weibull variable of shape 3 and scale 24^(1/3). Moreover W/n tends to 2 in every finite positive absolute moment, in the sense that E|W/n−2|^r → 0 for each r>0. In particular the prime-row period mean is (2+o(1))n.

The quantifiers are random interval start and prime rows. The claimed Erdős 711 target concerns the worst interval and all integer rows. This note provides an auxiliary result. The analytical proof has received a separate mathematical audit. The finite arithmetic and numerical checks accompanying it have narrower scopes.

## 1. First hits and components

Write r_p for the first position in [1,p] divisible by p after the chosen start. The r_p are independent and uniform, by the Chinese remainder theorem. This remains true after adding any fixed shift to the start. For a block [1,B] with B≥n, represent a large prime by the edge from r_p to r_p+p if that position fits. Otherwise represent it by a loop at r_p. An ordinary edge uses two genuine hits and a loop uses the only hit in the block. Ordinary edge lengths identify their prime labels. Multiple loops at a vertex are allowed.

An edge can be assigned injectively to one of its endpoints precisely when every component has at most as many edges as vertices. Necessity follows by counting. For a tree, assign each edge to the child after choosing a root. For a unicyclic component assign the cycle edges cyclically to their endpoints and all remaining edges away from the cycle. A cycle of length one consumes its loop vertex.

A component with more edges than vertices contains a connected subgraph with one more edge than vertices and minimum degree at least two. Use a spanning tree and two further edges, then prune leaves. In its degree sum the excess above degree two is exactly two. If a single vertex has degree four, the subgraph is two cycles meeting there. If two vertices have degree three, following their degree-two chains gives either three paths between them (theta) or a cycle at each joined by a path (barbell). This includes loops as cycles. These subgraphs always use distinct edge labels.

## 2. Ordinary edges

For a band of primes y<p≤N, put s=2 sum(1/p) over the band. In a block of length B≤2N, the expected number of embedded labeled witnesses can be bounded by exposing their vertices in a fixed order. From a specified vertex a free ordinary step costs at most s, by summing the two signs and weights 1/p. An ordinary step forced to a specified endpoint costs at most 1/y, since its length fixes its label and its lesser endpoint fixes the first-hit residue. Invalid positions or residues contribute zero. For a witness with distinct labels the probability is the product of the individual weights. One can relax avoidance restrictions when bounding these sums of nonnegative weights, after using independence on distinct labels.

For a theta, start at one branch vertex and trace the first path freely. Trace the other two paths forcing each last step to the known second branch vertex. Summing over the three positive path lengths bounds the expected count by B s / [y²(1−s)³] for s<1. For two ordinary cycles, choose a root at the start of the joining path, close one cycle there, trace the joining path of length ≥0, then close the second cycle. The two forced steps and the three geometric length sums cost at most B / [y²(1−s)³]. Every ordinary obstruction therefore has probability at most

    2 B / [y²(1−s)³].

For a=5/8 and y=floor(N^a), Mertens' prime reciprocal estimate gives s→2 log(8/5)<1. In a block of length 2N there are no loops. This band can be matched using the block except with probability O(N^(1−2a)).

## 3. A short block for small primes

Set N0=n and Nj=floor(N(j−1)^a) for j=1,2,3. Write y=N1. Reserve three successive blocks of lengths 2N1, 2N2 and N3². In the first two blocks apply the preceding result to (N2,N1] and (N3,N2], respectively. In the last, greedily match every prime ≤N3, since each has at least N3 available hits and fewer than N3 rows have already been matched. The deterministic total length R=2N1+2N2+N3² is O(n^(5/8)), since 2a³<a. Each block can start at any deterministic offset. The failure probability for this construction is O(n^(−25/256)), using a²(2a−1)=25/256. In particular R=o(S).

## 4. Singletons and other obstructions

Return to the main band y<p≤n, in a block of length B=2n−d where 0≤d=o(n) and B≥n. All possible singleton positions belong to the integer strip I=[n−d+1,n] of length d. Only labels p>B/2 can be singletons. At a prescribed point in I the sum of weights of possible singleton labels is bounded by λ=O(d/n) for d≥1, using at most d integers, each of size at least (n−d)/2. The case d=0 has no singletons.

If the degree-excess witness contains exactly one loop, it includes a loop, a joining path (possibly empty) and an ordinary cycle. Root at the loop, expose the path, then expose the cycle with its last edge forced. After summing both lengths the bound is O(d λ/[y(1−s)²])=O(d²/(ny)).

If there are two loops at different vertices connected by a path of positive length, root at the first loop. The last ordinary step must land in I. Its length p must satisfy 2p≥n−d+1 because its upper endpoint is at most 2p. From a fixed penultimate vertex there are at most 2d signed steps into I, each of weight O(1/n). Summing earlier steps and both loop labels gives O(d λ²(d/n)/(1−s))=O(d⁴/n³). These estimates use distinct labels in the originating witness, including the loop labels.

Two loops at the same vertex are an actual obstruction even when all hits are allowed: both rows have that vertex as their only choice. Denote this collision count at width B by Z(B), using all primes. For B close to 2n all potential singleton primes are in the main band. The probability that the main-band certificate fails while Z(B)=0 is at most

    O(n/y² + d²/(ny) + d⁴/n³).

All three terms tend to zero if d=O(S). At d=O(R) they tend to zero at polynomial rates.

## 5. Poisson limit for singleton collisions

For B=2n−d and a candidate prime p>B/2 the singleton positions form the nested intervals [B−p+1,p]. For p<q the collision probability is (2p−B)/(pq). Thus the exact expected count is

    Λ(B) = sum_{B/2 < p < q ≤ n} (2p−B)/(pq).

Suppose d/S→t>0. The prime number theorem in short intervals, for example Huxley's range h≥x^(7/12+ε) for a fixed sufficiently small ε>0, gives weak convergence of the measure (log n)/d times the counting measure on the scaled deficits (n−p)/d in [0,1/2] to Lebesgue measure on that interval. Indeed, apply the prime number theorem on each fixed positive-length subinterval of the deficit coordinate, whose unscaled length is a constant multiple of d and whose endpoints are asymptotic to n. The denominators pq/n² tend to one uniformly. The continuous pair kernel is 1−2 max(u,v), and diagonal terms after scaling vanish. Consequently

    Λ(B) ∼ d³/(n²(log n)²) ∫₀^(1/2) u(1−2u) du
         = d³/(24 n²(log n)²) → t³/24.

To verify the Poisson law by factorial moments, expand the kth falling factorial of Z in ordered lists of k distinct unordered pairs. For disjoint pairs all events are independent. For overlapping pairs, draw the collision graph on label vertices. If it has v labels and c connected components, the probability for fixed labels is O_k(d^c/n^v), since all residues in each component must equal a single position of I. There are O_k(d^v) choices. Every component has at least two vertices and at least one has three or more, so v>2c. With d=O(n^(2/3)(log n)^(2/3)), the bound O_k(d^(v+c)/n^v) tends to zero. There are finitely many types for each fixed k.

The disjoint portion equals Λ(B)^k+o(1): in the unrestricted product expansion, a tuple sharing a label (including repeated pairs) uses v≤2k−1 labels and contributes in total O_k(d^v(d/n²)^k). Its exponent in n is at most −2/3. Thus factorial moments tend to (t³/24)^k. Bonferroni bounds of each fixed order and then passage to arbitrarily high orders give Pr(Z=0)→exp(−t³/24). The same factorial moments give Poisson convergence.

When d=O(R), the elementary bound Λ=O(d³/n²)=O(n^(−1/8)) suffices, with no short-interval prime theorem.

## 6. Matching and the first-order moments

Take H=floor(2n−tS) and reserve the final R slots. A match in the full interval requires Z(H)=0. A match is guaranteed if the main band succeeds in its first B=H−R slots and the small bands succeed in the reserve. Therefore

    Pr(Z(H−R)=0) − o(1) ≤ Pr(W≤H) ≤ Pr(Z(H)=0).

For t>0 both collision counts have the same limit. For t=0 the reserve case of the elementary mean bound applies. Continuity at zero also identifies the nonnegative limiting support. This proves the stated distribution and W/n→2 in probability. In the special case H=2n all the estimates give Pr(W>2n)=O(n^(−25/256)).

For the moment claim let L_j count the prime divisors at most n of X+j. For each fixed j the indicators have probabilities 1/p and are independent. Hence E[2^L_j]=∏(1+1/p)=O(log n). In a block of length nb every prime has at least b hits. If each position belongs to at most b rows, every subset of rows has at least as many neighboring positions, by counting incidences. Hall's theorem gives a matching. A union bound and Markov's inequality yield Pr(W>nb)=O(nb(log n)2^(−b)). Choose b=ceil(C_r log n) with C_r sufficiently large that n^r Pr(W>nb)→0. Always W≤n² by the greedy bound. Above W=nb this deterministic bound controls the rth moment of W/n. On 2n<W≤nb the contribution is O(b^r n^(−25/256))=o(1). On W≤2n, convergence in probability and boundedness give the remaining moment convergence.

## Sources and scope

Erdős and Pomerance introduce width over an entire period for integer rows and study the prime worst-case variant in their concluding discussion. Chen's preprint, subsequently revised with Korsky, likewise studies worst-case widths. Neither worst-case exponent is an input to the proof above. The external number-theoretic inputs are the standard reciprocal-prime asymptotic and the prime number theorem in short intervals. No assertion about literature priority or the second-order asymptotic of the mean is needed.

- P. Erdős and C. Pomerance, “Matching the natural numbers up to n with distinct multiples in another interval,” 1980. https://math.dartmouth.edu/~carlp/PDF/matching.pdf
- K. Chen and S. Korsky, “Improved Bounds for Distinct Multiples in Intervals,” arXiv:2607.26450v2. https://arxiv.org/abs/2607.26450v2
- H. Montgomery and R. Vaughan, *Multiplicative Number Theory*, vol. III, §28.5, Theorem 28.5. https://personal.science.psu.edu/rcv4/Vol3/Vol3.pdf
