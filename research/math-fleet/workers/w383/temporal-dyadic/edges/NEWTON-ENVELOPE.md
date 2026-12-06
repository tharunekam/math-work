# A bitwise Newton support ceiling for the Rule 30 right edge

For a white exterior to the right of a rightmost black cell, let P_j be the least common temporal period of the physical moving diagonals 0,...,j in from that edge. For the singleton or arbitrary bits on the inner half-line,

    log₂ P_j ≤ j/2 + O(log* (j+2)).
    In particular limsup (P_j)^(1/j) ≤ √2.

This is an upper bound. The root prize is about a fixed spatial column, which takes a different moving offset at each age.

## Sources and the change in the bound

Michael Brunnbauer described integer-polynomial right-diagonal representations and period doubling in *Diagonals in elementary cellular automaton 30* (2019), https://brunni.de/findings30/. Tigran Nersissian, *Diagonal Periods and Newton Supports of Rules 30, 86 and 135* (2026), https://arxiv.org/abs/2609.25077, treats the singleton Newton supports, the first possible support index and an upper bound coming from a Fibonacci recursion. The evaluation-independent uniform Fibonacci bound also appears in Proposition 6.5 of *Computing functions through the orbits of dynamical systems: the case of cellular automata*, https://arxiv.org/abs/2610.34096. We use the same Newton basis and multiplicative Boolean structure. The estimates below solve a simple upper envelope using bitwise OR in place of index addition. The resulting exponential upper base √2 is smaller than φ. No broader priority claim is made.

## Exact bound on a recursively defined envelope

Put B_d(t)=binom(t,d) mod 2. In F₂, B_a B_b=B_(a OR b), by Lucas' bit criterion. Prefix summation sends B_d to B_(d+1) by the hockey-stick identity. A spatial layer may add its own constant B_0 at time zero. Write R_j(t)=x(t,t−j), with the boundary black originally at the origin. Its update is

    R_j(t+1) + R_j(t) = R_(j−1)(t) + R_(j−2)(t) + R_(j−1)(t) R_(j−2)(t).

Here R_(−1)=R_(−2)=0, R_0=1, and R_1(t)=R_1(0)+B_1(t). Thus every R_j has a finite Newton support. Define D_0=0, D_1=1, and

    D_(j+1)=1+max {a OR b : 0≤a≤D_j, 0≤b≤D_(j−1)}.

Induction bounds the largest nonzero Newton index in every R_j by D_j; choosing one argument zero includes the individual linear terms. Also D_(j+1)>D_j. All basis functions with index ≤D_j have common period 2^ceil(log₂(D_j+1)), so this bound applies to the entire physical prefix.

Let j_r be an index where D_(j_r)=H=2^r and write D_(j_r−1)=H−d. Start with j_0=1, d=1. In maximizing a OR b, a<H yields <H; at a=H the maximum equals H+(H−d). Thus D_(j_r+1)=2H−d+1. If d=1 this already gives the next power; its predecessor was H and the new deficit is H. If d>1 then H<D_(j_r+1)<2H, and maxOR(D_(j_r+1),H)=2H−1 by the explicit choices a=H and b=H−1. All admissible a,b<2H so this is maximal. Thus j_(r+1)=j_r+2 and the next deficit is d−1 in this case.

Consequently single-step increases in the power exponent occur at r=0,1,3,11,2059,... with exact rule r_next=r+2^r. At every other exponent the increase takes two spatial depths. If B(r) counts the exceptional indices <r, then **j_r=1+2r−B(r)**. The exceptional sequence dominates towers of two after its first few terms, so B(r)=O(log* (r+2)). Between consecutive powers there is at most one intermediate depth. These facts yield the claimed bound. The computation enumerates the abstract upper envelope; its exceptional exponents are not claimed to be realized by the singleton.

## Consequence for the fixed-center comparison

In SCALE-STABLE-SHELLS.md the left clock allows 5k−O(log k) left edge shells when N=2^k. The estimate here allows 2k−O(log k) right edge shells at the same time, with O(N/k²+k) exceptional offsets as before. For instance take u=max(0,k−ceil(4log₂(k+2))−10). Choose v=max(0,2u−ceil(C log₂(u+2))) with a sufficiently large absolute constant C to dominate the O(log*) term. Then the joint prefix through v has a power-of-two period dividing 2^u. The right and left temporal clocks divide the same 2^u; the common settling time and boundary offsets retain the required o(N) size. The stationary-center comparison still leaves its strict-interior correlation uncontrolled.

The independent executable verifies the envelope twice (bit-digit dynamic programming for maxOR and the two-transition power-frontier formulas), as well as the actual selected Newton support through depth 27. Its integer bounds and periods are included in newton-envelope-replay.json. The infinite ceiling here is a written mathematical proof, with the finite-state arithmetic isolated for a strict Lean check.
