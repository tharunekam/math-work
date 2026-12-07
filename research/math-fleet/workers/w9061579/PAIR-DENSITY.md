# A087597: simultaneous triangular-index coincidences at decimal precision

Let T(n)=n(n+1)/2. The open theorem asks for infinitely many different triangular inputs whose entire adjacent-digit difference is triangular. The following local result counts pairs of indices, giving each compatible index its multiplicity. It does not assert an exact integer coincidence.

**Theorem.** Choose independent uniform even-index parameters u modulo 10^(k+1) and v modulo 10^k. Write f(u)=T(2u)=2u²+u. From the lowest k+1 digits of f(u), padded to that length, form the k adjacent absolute differences, with the units edge in the units position. Call the resulting residue D_k. There is a finite positive constant C for which

    Pr[D_k = f(v) mod 10^k] = 10^(-k) (C + O((9/10)^k)).

The same probability is the natural density for two independent unrestricted natural indices at fixed k. Indeed the period of T modulo 10^s divides 2·10^s, and the involution n ↦ −1−n identifies its odd half with its even half. Sufficiently large input triangles have at least k+1 digits, so any exceptional short-input padding disappears in the density.

## Root multiplicities

Use a uniform sequence of independent decimal digits d_0,d_1,… from low to high. Write X for their decimal-adic value and Y for the value with digits |d_i−d_(i+1)|. Write R_s(z) for the number of square roots of 8z+1 modulo 5^s. The map f is a permutation modulo 2^s by its difference identity, and 8f(v)+1=(4v+1)². The Chinese remainder theorem therefore gives exactly R_s(z) inverse residues modulo 10^s. The normalized collision probability is precisely

    C_k = E[R_(k+1)(X) R_k(Y)].

For t=v_5(8z+1)<s, this weight has stabilized. It is zero when t is odd or the remaining unit is a nonsquare, and otherwise is 2·5^(t/2). In the still singular class t≥s it equals 5^floor(s/2). In all cases R_s(z) ≤ 2·5^(min(t,s)/2). The geometric estimates below imply that the two valuations are finite almost surely. Denote the eventual weights by R(X), R(Y).

## Three digits give strict joint savings

Condition on the current input digit d. For a block of three fresh digits e_0,e_1,e_2, put

    U=e_0+10e_1+100e_2,
    V=|d−e_0|+10|e_0−e_1|+100|e_1−e_2|.

For any prescribed residues U,V modulo 125, at most five of the 1,000 blocks realize them. The simple exhaustive calculation sorts the eight possibilities U=a+125j, 0≤j<8, by their corresponding V modulo 125. Five is attained for d=0 and a=V=25. Consequently a joint restriction gains a factor at most 5/1000 per three fresh digits, whereas a single input restriction admits two choices per digit. A single output restriction admits at most three choices: a prescribed absolute difference modulo 5 allows at most the distances r and r+5 for r>0, and four neighbors at those distances would span at least 12; for r=0 there are at most two choices.

For nonnegative i,j, let A_i,B_j denote the events that 5^i divides 8X+1 and 5^j divides 8Y+1 respectively. With θ=5^(1/3)/10, uniformly in i,j,

    Pr(A_i ∩ B_j) ≤ K θ^min(i,j) (1/5)^max(i−j,0) (3/10)^max(j−i,0).

To see the one-digit alignment explicitly, reveal d_0 first. If the desired input residue is consistent, its remaining condition specifies the next i−1 digits modulo 5^(i−1): subtract d_0, divide by 5 and invert 2. The output condition starts with the edge from d_0 to d_1 and has precision j. Three-digit blocks peel off in both congruences because 10³=5³·2³. After removing each block, the next prescribed residues depend on it, and the uniform fiber bound applies conditional on every preceding choice. Use the single-variable bounds for any remaining one-sided tail and absorb the initial digit and the fewer than three ungrouped digits into K. If i=0 the output-only bound applies immediately.

## Convergence and positivity

Let h=v_5(8X+1), l=v_5(8Y+1). For fixed finite h,l the product of weights stabilizes as stated. The expectation of 5^((h+l)/2) on max(h,l)≥k is bounded by the sum of 5^((i+j)/2) Pr(A_i ∩ B_j) over max(i,j)≥k. For i≥j the summand is at most K(5θ)^j(1/√5)^(i−j); for j≥i it is at most K(5θ)^i(3√5/10)^(j−i). All three geometric factors are less than 9/10. Summing on the diagonals gives O((9/10)^k). This dominates both finite and limiting weights on the exceptional set and proves the claimed estimate with C=E[R(X)R(Y)]. In particular the singular classes of the two triangular maps do not cause the normalized pair count to diverge.

On d_0=d_1=0 both discriminants are 1 modulo 5 and each has two roots at every precision. Thus C≥4/100. The weighted constant concerns independently sampled indices; the earlier W9061561 ratio counts distinct reachable output residues without these multiplicities. Distribution at fixed decimal precision alone cannot give exact equality of two unbounded natural numbers.
