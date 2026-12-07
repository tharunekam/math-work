# Biased first-passage law for Rule 30

Initialize each site of the integer line independently, black with probability p and white with probability q=1−p, where 0<p<1. For k≥1 the probabilities of k successive white or black observations at one fixed site, starting at time zero, are
$$
S_0(k)=q^{2k-1}+p^{1+\lfloor k/2\rfloor}q^{\lceil k/2\rceil}
\left(\sum_{j=0}^{\lfloor k/2\rfloor-1}R^j
+q\sum_{j=0}^{\lfloor(k-1)/2\rfloor-1}R^j\right),
\qquad R=q^3/p,
$$
$$S_1(k)=p^{\lceil k/2\rceil}q^{\lfloor k/2\rfloor}.$$
Empty sums vanish. These formulas use David Condrey’s constant-trace fibers and finite triangular uniqueness (Lemma 1, Theorems 2 and 3, with support-radius applications in Theorems 6 and 7, [arXiv:2609.09431](https://arxiv.org/abs/2609.09431)). W383’s Rule30WhiteFiber.first_black_iff provides a kernel-checked finite interface. The probability and extreme-value statements here are mathematical derivations.

Split the white event by eastern distance d to the first black. When d≥k its entire base of 2k−1 sites must be white, giving q^(2k−1). For 1≤d<k the eastern segment requires d white bits starting at the center followed by one black bit. The independent k−1 western bits follow the forced template, with 1+floor(k/2)−floor((d+1)/2) black bits. Increasing d by two multiplies the probability by q³/p. The d=1 and d=2 terms have ratio 1:q whenever both occur. For the black event the k western bits including the center follow the fixed checkerboard. At p=1/2 each probability equals 2^(−k).

## Decay and longest initial wait

Set λ=max(q²,√(pq)). When q³≠p, S₀(k) lies between positive p-dependent constants times λᵏ. At q³=p it lies between positive constants times kλᵏ as k grows. This follows from the two geometric sums. The dominant exponential changes between a white light cone and the alternating continuation.

Let T_N be the maximum first-black waiting time among the first N sites of one such random initial row. Almost surely
$$\lim_{N\to\infty}\frac{T_N}{\log N}=\frac{1}{-\log\lambda}.$$
The event at one site has probability S₀(k) and depends on just 2k−1 initial bits. A union bound gives P(T_N≥k)≤NS₀(k). Taking sites spaced 2k−1 apart gives the independent bound P(T_N<k)≤exp(−floor(N/(2k−1))S₀(k)). Set k nearest (1±ε)log N/(−log λ) and sum the error probabilities over N=2ⁿ. Borel–Cantelli and monotonicity give the limit since log(2ⁿ⁺¹)/log(2ⁿ) tends to one.

The independent complete enumeration evolves all 174,762 finite inputs across k=1,…,9, tabulates monochrome traces by initial Hamming weight, and checks both formulas at five rational biases with exact arithmetic. The infinite singleton seed has a specified initial condition and is outside this random ensemble.
