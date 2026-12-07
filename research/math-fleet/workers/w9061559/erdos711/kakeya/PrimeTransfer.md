# Prime matching, full matching, and the mild arithmetic Kakeya conjecture

For n≥2 let h(n) and g(n) denote the least numbers of consecutive integer slots required, uniformly over starting points, to match the primes ≤n and all positive integers ≤n, respectively. The catalog's open-interval length for all divisors is g(n)+1. Let K_k(n) denote the least size of an integer set carrying a k-term arithmetic progression for every positive difference ≤n.

The following three assertions are equivalent:

1. g(n)≤n^{1+o(1)}.
2. h(n)≤n^{1+o(1)}.
3. For every η,δ>0, K_{ceil(n^η)}(n)≥n^{1−δ} for all sufficiently large n.

The third condition is Bourgain's *mild arithmetic Kakeya conjecture*, equation (1.1) of Green–Ruzsa and Conjecture 4.2 of Demeter's survey. The elementary finite bridge below gives the quantitative inequality

    g(n) ≪ h(n)^2 log(n) / n.

This estimate transfers near-linear growth. Substituting the current n^{4/3}-scale upper bound for h(n) does not improve the published all-integer upper bound. The prime number theorem supplies the displayed sharp dyadic asymptotic. Elementary Chebyshev bounds suffice for the order-of-magnitude transfer, as shown below. The finite statements keep the prime weight explicit.

## Weighted finite converse

Let H,k be positive integers and D a finite pairwise-coprime set of positive integers d satisfying d≤H≤kd. Suppose every length-H interval has an injective assignment of multiples to D. If a finite set A⊂Z contains a k-term arithmetic progression of every direction d∈D, then

    H |A| ≥ ∑_{d∈D} d.

Choose a start x_d for each progression. Choose s uniformly modulo H, and write u_d for the representative of x_d+s in {0,…,H−1}. Keep d when u_d<d. The expected size of the retained set is (∑d)/H. For any realized set, use the Chinese remainder theorem to choose a positive initial integer z with z+u_d≡0 modulo each retained d. In the H slots z+y, 0≤y<H, all hits in direction d occur exactly at relative positions y=u_d+jd for j≥0. Since H≤kd, such j satisfy j<k. Thus every hit residue y modulo H lies in the image of A+s. These H slots have pairwise distinct residues modulo H. The injective assignment restricted to the retained d therefore shows the number retained is at most |A|. Taking the expectation proves the inequality.

At H=h(n) one has H≥max{p:p≤n}, since some H-slot interval would otherwise miss a largest prime. For k≥ceil(2H/n) take D to be the primes in (n/2,n]. Then

    H K_k(n) ≥ S_n,    S_n = ∑_{n/2<p≤n, p prime} p
                                ∼ (3/8)n²/log n.

The constant 3/8 follows by partial summation from the prime number theorem. If H=n^{1+o(1)}, k=ceil(n^η) eventually exceeds 2H/n for each η>0. This gives K_k(n)≥n^{1−o(1)}, proving 2 ⇒ 3. Since g≥h, 1 ⇒ 2 is immediate. The finite inequality in ArithmeticKakeya.md proves 3 ⇒ 1.

## Direct weighted transfer from primes to unrestricted directions

The following argument proves 2 ⇒ 1 quantitatively, without invoking the mild conjecture as an intermediate hypothesis. Fix n≥2, set H=h(n), take a prime n<q<2n, and put k=ceil(2H/n), so that kp≥H for every prime n/2<p≤n. Suppose A⊂F_q supports k-term progressions for each direction in D⊆[1,n]. Choose a progression start x_d for each d∈D. Choose λ uniformly from F_q^× and s uniformly and independently from F_q.

A prime r∈(n/2,n] occurs in λD with probability |D|/(q−1), because the directions D give distinct nonzero residues modulo q. When it occurs, there is a unique preimage d. Conditional on λ, the representative u_r∈[0,q−1] of λx_d+s is uniform; retain r if u_r<r. Because r<q, its conditional retention probability is r/q. The expected number retained is |D|S_n/[q(q−1)].

Use CRT to align the retained primes just as in the weighted converse. Every hit in the H slots has a relative position y=u_r+jr for some j<k. Therefore its residue modulo q belongs to λA+s. Prime matching supplies distinct slots for the retained primes. For fixed λ,s, their number is bounded by the actual slot capacity

    C(λ,s) = #{0≤y<H : y modulo q belongs to λA+s}.

For fixed λ and each slot y, precisely |A| shifts s satisfy the membership condition. Summing first over y gives ∑_s C(λ,s)=H|A|. Taking expectations in the pointwise matching estimate proves the exact finite inequality

    |D| S_n ≤ (q−1) H |A|.

Hence the integer

    b = ceil((q−1)H / S_n)

is a valid expansion constant simultaneously for all D and A. The disjoint Hall blocks of length kn from ArithmeticKakeya.md now give

    g(n) ≤ kn b.

Bertrand's postulate gives q<2n and H≫n through a prime in (n/2,n]. Consequently k≪H/n and b≪(H/n)log n, proving the claimed prime-to-all estimate.

More generally take a fixed θ between 0 and 1, restrict to primes θn<p≤n, set k=ceil(H/(θn)), and write S(θ)=∑_{θn<p≤n}p. The same proof gives g(n)≤nk ceil((q−1)H/S(θ)). By the prime number theorem, one may choose q=(1+o(1))n and S(θ)∼(1−θ²)n²/(2log n).

Here H/n→∞ already follows from the weighted finite converse and Green–Ruzsa, Theorem 1.7 (published numbering). Otherwise H≤Cn on a subsequence, so for fixed sufficiently large k≥2C the weighted converse would give K_k(n)≫_C n/log n there, whereas Theorem 1.7 gives K_k(n)≤n^{1−ε_k} eventually for some ε_k>0. Thus both integer roundings cost a factor 1+o(1). Minimizing 2/[θ(1−θ²)] at θ=1/√3 yields the explicit asymptotic transfer

    g(n) ≤ (3√3+o(1)) h(n)² log n / n.

This constant optimizes the displayed single-band argument with a fixed cutoff θ.

## Deterministic alignment from slightly longer progressions

Let P be any nonempty subset of the primes ≤n and let r₀=min P. With n<q<2n prime, set

    k = ceil((H+q)/r₀),    b = ceil((q−1)H/(q |P|)).

Every set A⊂F_q carrying k-term progressions in each direction in D⊆[1,n] satisfies |D|≤b|A|. In particular g(n)≤nkb.

Indeed, fix λ≠0 and s. For each r∈P∩λD, the transformed progression starts at a representative 0≤a<q. Let t₀=ceil((q−a)/r) and u=a+t₀r−q. Then 0≤u<r. Use CRT to choose z so that z+u is divisible by r simultaneously for these primes. A hit at slot y<H then has y=u+jr for some j≥0 and

    (t₀+j)r=q−a+y<q+H≤kr.

Thus t₀+j<k, so every such slot y reduces into λA+s. Matching bounds the cardinality of P∩λD by the slot capacity C(λ,s) for every λ and s. The mean over s equals H|A|/q, while the mean of |P∩λD| over λ equals |P||D|/(q−1). This proves q|P||D|≤(q−1)H|A| and the displayed finite estimate.

For P consisting of the primes θn<p≤n, PNT gives |P|∼(1−θ)n/log n, and one can take q∼n. As H/n→∞, the additive q in the progression length and the ceiling on b cost a factor 1+o(1). The estimate is g(n)≤(1/[θ(1−θ)]+o(1))H²log n/n, hence

    g(n) ≤ (4+o(1)) h(n)² log n / n

at θ=1/2. The earlier weighted estimate uses shorter progressions at finite n. The deterministic estimate has the stronger displayed asymptotic coefficient.

## Sources and scope

Green–Ruzsa, Proposition 4.1, already connects arbitrary prime multiple unions with arbitrary-direction progression sets via prime embeddings, covering and CRT. Chen–Korsky Appendix A already gives the disjoint-block implication from a fixed-length arbitrary-direction growth estimate. Terence Tao's 711 discussion gives a geometric heuristic from the matching question toward Kakeya. This argument fixes the primes in the dyadic range below n, uses the growing-length conjecture, and gives explicit inequalities in the same size parameter n. No historical priority is asserted.

- Green and Ruzsa, *On the arithmetic Kakeya conjecture of Katz and Tao*, in particular (1.1) and Proposition 4.1. https://doi.org/10.1007/s10998-018-0270-z
- Demeter, *Bourgain’s work in Fourier restriction*, Conjecture 4.2. https://doi.org/10.1090/bull/1717
- Chen and Korsky, *Improved Bounds for Distinct Multiples in Intervals*, especially Appendix A. https://arxiv.org/html/2607.26450v2
- The Erdős 711 discussion and its 2025 geometric heuristic. https://www.erdosproblems.com/forum/thread/711
- The corresponding prime matching function appears in Erdős 860. https://www.erdosproblems.com/860

## Elementary prime density estimate

The order estimate also follows from elementary two-sided Chebyshev bounds. Fix a,A>0 with a x/log x≤π(x)≤A x/log x for large x. Choose c>0 such that 2Ac<a/2. For large n, π(cn)≤2Ac n/log n, so [cn,n] contains at least (a/2)n/log n primes, each at least cn. Their total weight is at least (ac/2)n²/log n. Use k=ceil(H/(cn)) in the same affine argument to obtain g(n)≪H² log n/n. The sharper dyadic asymptotic with coefficient 3/8 uses the prime number theorem.
