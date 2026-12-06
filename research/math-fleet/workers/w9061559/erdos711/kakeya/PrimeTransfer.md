# Prime matching, full matching, and the mild arithmetic Kakeya conjecture

For n≥2 let h(n) and g(n) denote the least numbers of consecutive integer slots required, uniformly over starting points, to match the primes ≤n and all positive integers ≤n, respectively. The catalog's open-interval length for all divisors is g(n)+1. Let K_k(n) denote the least size of an integer set carrying a k-term arithmetic progression for every positive difference ≤n.

The following three assertions are equivalent:

1. g(n)≤n^{1+o(1)}.
2. h(n)≤n^{1+o(1)}.
3. For every η,δ>0, K_{ceil(n^η)}(n)≥n^{1−δ} for all sufficiently large n.

The third condition is Bourgain's *mild arithmetic Kakeya conjecture*, equation (1.1) of Green–Ruzsa and Conjecture 4.2 of Demeter's survey. The elementary finite bridge below gives the quantitative inequality

    g(n) ≪ h(n)^2 log(n) / n.

This estimate transfers near-linear growth. Substituting the current n^{4/3}-scale upper bound for h(n) does not improve the published all-integer upper bound. The prime number theorem is used only to estimate the weight of a dyadic interval of primes. The finite statements keep this weight explicit.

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

Use CRT to align the retained primes just as in the weighted converse. Every hit in the H slots has a relative position y=u_r+jr for some j<k. Therefore its residue modulo q belongs to λA+s. Each residue modulo q occurs at most ceil(H/q) times among the H slots. Prime matching supplies different slots for the retained primes, so their number is at most ceil(H/q)|A|. Taking expectations gives

    |D| S_n ≤ q(q−1) ceil(H/q) |A|.

Hence the integer
    b = ceil( q(q−1)ceil(H/q) / S_n )
is a valid expansion constant simultaneously for all D and A. The disjoint Hall blocks of length kn from ArithmeticKakeya.md now give

    g(n) ≤ kn b.

Bertrand's postulate gives q<2n and the same postulate gives H≫n through a prime in (n/2,n]. Consequently k≪H/n, ceil(H/q)≪H/n and b≪(H/n)log n, proving the claimed prime-to-all estimate.

## Sources and scope

Green–Ruzsa, Proposition 4.1, already connects arbitrary prime multiple unions with arbitrary-direction progression sets via prime embeddings, covering and CRT. Chen–Korsky Appendix A already gives the disjoint-block implication from a fixed-length arbitrary-direction growth estimate. Terence Tao's 711 discussion gives a geometric heuristic from the matching question toward Kakeya. This argument fixes the primes in the dyadic range below n, uses the growing-length conjecture, and gives explicit inequalities in the same size parameter n. No historical priority is asserted.

- Green and Ruzsa, *On the arithmetic Kakeya conjecture of Katz and Tao*, in particular (1.1) and Proposition 4.1. https://doi.org/10.1007/s10998-018-0270-z
- Demeter, *Bourgain’s work in Fourier restriction*, Conjecture 4.2. https://doi.org/10.1090/bull/1717
- Chen and Korsky, *Improved Bounds for Distinct Multiples in Intervals*, especially Appendix A. https://arxiv.org/html/2607.26450v2
- The Erdős 711 discussion and its 2025 geometric heuristic. https://www.erdosproblems.com/forum/thread/711
- The corresponding prime matching function appears in Erdős 860. https://www.erdosproblems.com/860
