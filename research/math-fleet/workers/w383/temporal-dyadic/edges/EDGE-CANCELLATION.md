# Both light-cone edges in the dyadic singleton center identity

Write x(s,j) for the genuine singleton Rule 30 orbit, c(s)=x(s,0), and A(s,j)=x(s,j)x(s,j+1). All equalities of bits below are in F₂. Put N=2^k with k≥1. Let K(d,h) be [X^h](1+X+X²)^d, zero outside its polynomial support. Define I_N(t) as the XOR of A(s,j) for s=t+N−1−d, 0≤d<N, **−s<j<s−1** and K(d,d+j)=1.

For every 0≤t<N there is an exact stationary-center identity

    c(N+t) = c(t) + [t=0] + I_N(t).

In particular c(N)=I_N(0). For 1≤t<N the two edge source parities are both one and cancel. Their individual values hold even when the temporal center bits have an arbitrary empirical discrepancy. The identity leaves the signs of the strict-interior sum undetermined.

## Derivation

Expanding the rule once gives Rule 150 plus A. Iterating this additive inhomogeneous recurrence for N steps gives the nonlinear correction Σ_{d=0}^{N−1} Σ_j K(d,d+j) A(t+N−1−d,j). Its homogeneous part is c(t) at the origin when t<N, by Frobenius and the singleton cone. This is the expanded form of the four verified declarations in DyadicAnd.lean (449d9f13c83b0a6504c7287f1dc506ff93caaaa5, run 47605612295).

The outermost two cells of the singleton cone are black at every s. At s=0 these coincide. At positive times the cell immediately inside the **left** edge is black: substituting the exterior white and the black edge into the rule proves this at every step. Immediately inside the **right** edge the bit toggles each step, starting with false at s=0. Hence left-edge adjacent pair weight is [s>0], right-edge weight is s mod 2. For s>0 their adjacent-pair locations are distinct even at s=1. At s=0 both weights vanish.

Set P=1+X+X². With the variable Y marking u=s−t, the polynomial of the nonlinear coefficient rows is

    Σ_{d=0}^{N−1} Y^(N−1−d) P^d = (Y+P)^(N−1).

This uses the oddness of all binomial coefficients in row N−1, or the binary geometric product. For a left-edge source j=−s, reflection in the coefficient row gives h=d+s=N+t−1. Summing coefficient weights by Y=1 gives [X^(N+t−1)](X+X²)^(N−1)=1 for all 0≤t<N. At t=0 the one invalid s=0 term has coefficient at the central power of P^(N−1) equal to 1: the product of the signed-displacement factors (X^(−2^i)+1+X^(2^i)) has just the all-zero choice for total displacement zero, by looking at the largest nonzero summand. Thus the actual left-edge XOR is [t>0].

For a right-edge source j=s−1, h=d+s−1=N+t−2. Its actual weight is (t+u) mod 2, so take t times the evaluation at Y=1 plus the first formal derivative there. The derivative is (X+X²)^(N−2). At the indicated power, the first evaluation is [t≥1], and the derivative is [t even], because (1+X)^(N−2) contains every even power up through N−2 once. Thus the right-edge XOR is 1 for every t including t=0. Adding the two edges proves the display.

## Exact count at the first dyadic time

Let S_k=Σ_{d<2^k} |supp P^d|. The classical Rule 150 row-weight sequence is discussed by N. J. A. Sloane, *On the number of ON cells in cellular automata*, https://arxiv.org/abs/1503.01168. For completeness, the restricted singleton count here is C_k=Σ_{i<k}S_i, and precisely k of these C_k edge/interior source positions lie on the right edge, at absolute times 1,2,4,...,2^(k−1). No nonempty left-edge position is selected. In particular only the first right-edge pair is black and c(2^k) is the parity of **C_k−k** potentially active strict-interior motifs.

Here is a block count with no cancellation assumptions. For m=2^i, each P^q, q<m, consists of two blocks a,b of m coefficients with zero padding. The rows m+q consist of the four blocks a, a XOR b, a XOR b, b. Let E_i be the sum of the weights of a XOR b over q<m, and T_i the sum of the weights of b. Then S_(i+1)=2S_i+2E_i, T_(i+1)=T_i+E_i, E_(i+1)=2S_i. The last equality follows because the xor between halves of a lower row is the concatenation b,a, whereas for an upper row it simply returns that whole row. Thus S_0=1,S_1=4 and S_(i+2)=2S_(i+1)+4S_i.

At t=0, the allowable powers h satisfy 2d−N+1≤h≤N−2. By reflection the two excluded tails have weights T_k and T_k+B_k where B_k counts column N−1. When d=N−1 the exclusions are adjacent, as required. Column N−1 has just its one coefficient at d=N−1: upper rows end at 2m−2, and in lower rows that coefficient equals the previous column m−1. Thus B_k=1. Hence C_k=S_k−2T_k−1, C_0=0 and C_(k+1)−C_k=S_k. In particular C_k/S_k tends to 1/√5.

For the right-edge column N−2 restrict to d<N−1, since the zero-time cone has no pair. At k=1 only s=1 occurs. In upper rows d<m the only possible coefficient is the endpoint at d=m−1 (s=m). In lower rows d=m+q<N−1 and m≥2, column 2m−2 equals column m−2 of P^q, because 2q≤2m−4. So its remaining selected times repeat precisely those for m. This proves the listed power-of-two times.

## Verification boundary

This file proves the reduction mathematically. The adjacent independent executable recomputes actual Rule 30 rows and every Green coefficient; it checks both edge parities separately, the strict-interior identity for each t, the C_k count, and the participating times. The attached replay covers all 254 pairs (k,t) for 1≤k≤7. It does not substitute for a Lean proof of the new general reduction. The root's required uniform discrepancy estimate is open.
