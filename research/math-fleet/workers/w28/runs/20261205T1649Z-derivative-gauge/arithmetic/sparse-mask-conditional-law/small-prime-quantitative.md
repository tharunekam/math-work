# Quantitative excess at prime cutoffs below log H

Write L=log H and ℓ=log L. At a point of finite positive ordinary derivative, condition the ordinary Euler product on x+1/H<R<x+2/H. Let q_p be the chance of selecting p given the earlier marks. For every fixed C≥1, already through P=exp(ℓ−ℓ^(2/3)), with conditional probability tending to one,

    ∑_{p≤P} (q_p−min(1,C/p))₊ ≥ c_C log log ℓ.

The fourfold iterated logarithm gives a quantitative strengthening of the previous divergence. Through P=L^a for any fixed a>1 the lower bound is c_C log ℓ. Only a polynomial window probability ≥H^(−D) and power separation |φ(v)/v−x|≥b v^(−d) for all squarefree v are needed. Finite upper ordinary density supplies the latter with d=2 by the earlier W28 cylinder bound.

## Transport at a specified accuracy

Suppose a random prime mask restricted to p≤P approximates x within η with probability tending to one, where P→∞ and η→0. Put V=min(P,1/η). In every coupling with independent comparison bits S_C of means min(1,C/p), the true mask has at least c(C,d) log log V primes outside S_C with probability tending to one. The error probability is uniform over couplings.

Apply the independently documented good-gap estimate in ../common-mask-mid-prime-entropy/. Explicitly choose P_i=exp(B^i) and Y_i=(∑_{p≤P_i,p∈S_C}log p)/log P_i. The independent increments Y_i−Y_(i−1)/B have means and variances bounded by A_C uniformly in B≥2 by the weighted Mertens estimates. The strong law and the geometric sum give limsup J⁻¹∑_{i≤J}Y_i≤2A_C. Fix M≥16(A_C+1), then B>4Md+4. Each comparison gap (P_i,P_(i+1)] is empty with probability tending to B^(−C), independently of Y_i. The bounded martingale differences obtained by subtracting these means times the indicator Y_i≤M have partial sums o(J). In the block J/2≤i≤J−1 at most (1/8+o(1))J indices have Y_i>M; subtracting partial sums at the two endpoints shows that at least B^(−C)J/8 indices have both Y_i≤M and an empty gap, eventually almost surely. Beyond every such gap the comparison reciprocal tail is eventually ≤P_(i+1)^(−1/2) by Markov and Borel–Cantelli.

Take J=floor(log log V /log B). Let r count true extra primes through P and assume r≤J. For a good index put U_i=(∑_{p≤P_i,extra}log p)/log P_i. If U_i≤M and the gap has no extra mark, the true prefix label v through P_i satisfies log v≤2M log P_i. Its distance from x is at most η plus the reciprocal sum of retained primes beyond the gap. Thus on the approximation event

    |φ(v)/v−x| ≤ P_(i+1)^(−1/2)+(J+1)/P_(i+1) ≤ 2P_i^(−B/2).

Indeed P_(i+1)≤V≤1/η and sqrt(P_(i+1)) grows faster than J uniformly in the chosen block. This contradicts power separation. Each good interval therefore contains an extra mark or has U_i>M. The disjoint intervals charge each extra at most once directly. Its total contribution to ∑U_i is at most B/(B−1) by geometric decay. Consequently B^(−C)J/8≤r(1+B/[M(B−1)]) unless r>J. The excluded comparison and approximation events use only their marginals.

For the common-uniform coupling, the count Z has compensator A=∑(q_p−min(1,C/p))₊. Iterating the one-step Bernoulli generating-function inequality gives E exp(Z−(e−1)A)≤1. On Z≥c log log V and A≤(c/2)log log V its exponent diverges. This proves the same order of lower bound for the predictable excess.

## Truncating the ordinary conditional law

Take Q=Lℓ². The ordinary tail T_Q=∑_{p>Q}B_p/p obeys E exp(Q T_Q)≤exp(2(e−1)) as proved in README.md. Given a window of probability ≥H^(−D), with probability 1−O(H⁻²) this tail is ≤(D+2)L/Q. For P=exp(ℓ−ℓ^(2/3)), the quantitative Mertens estimate ∑_{p≤z}1/p=log log z+constant+O(1/log z) gives a deterministic bound on the intermediate tail:

    ∑_{P<p≤Q}1/p ≤ log((ℓ+2 log ℓ)/(ℓ−ℓ^(2/3))) + O(1/ℓ) ≤ 3ℓ^(−1/3).

The truncated product thus approximates x within η=5ℓ^(−1/3) with probability tending to one; product loss is at most reciprocal loss and the original window error is ≤2/H. Now log log V=log log ℓ+O(1). For P=L^a with fixed a>1 take Q=P to obtain η=2(D+2)L^(1−a) and log log V=log ℓ+O_(a,D)(1). The estimates constrain prospective derivative points. A contradictory upper bound and a complete proof of Erdős 50 remain open.
