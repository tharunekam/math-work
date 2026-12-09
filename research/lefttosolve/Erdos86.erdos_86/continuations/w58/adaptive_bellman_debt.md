# Exact adaptive parity closure and Bellman regret

Written theorem, with independently executed integer replay; not a Lean certificate or an unrestricted proof.

Let G be square-free on Q_n, n>=2, with e edges and V>0 geometric empty squares. Write E=n 2^(n-1), F=n(n-1)2^(n-3), D=2e-E>0. The vacancy ratio price lambda=(p-1/2)/v is D F/(2 E V). For any graph H on Q_n, its surplus-minus-price multiplied by 2EV is the integer

    W(H)=V(2 e(H)-E)-D v_count(H).

This scaling avoids all rounding, including in variable-depth trees.

A coordinate face C has m>=2 free directions J. Let e_i(C) count original i-edges in C, and z_ij(C) count original empty geometric ij-squares in C (unordered distinct pairs). For a set S subset J of retained rows define

    L_C(S)=V sum_{i in S} (2 e_i(C)-2^(m-1))
            -D sum_{i<j in S} z_ij(C).
    T(C)=max_{S subset J} L_C(S).

The score of any adaptive parity-glued graph is the sum of L_C(S_C) over its leaves. In fact every split crossing row has exactly half its edges (the child faces have dimension at least two), each replaced leaf row has half, and squares not wholly inside a leaf have a replaced parallel pair of opposite occupancy. The other squares are precisely the original empty squares with both directions retained. Global parity, not a leaf-specific parity convention, is used throughout. This also proves square-freeness and realizes every listed score by actual edges.

Define H(C), the optimum over all such adaptive trees rooted at C, by

    H(C)=T(C)                                   (m=2),
    H(C)=max(T(C), max_{i in J} (H(C_i0)+H(C_i1)))  (m>2).

The induction is exact: an admissible tree either terminates or has a first split i with two independent smaller admissible trees. Conversely any two optimal child trees glue to a valid parent tree. There are finitely many faces, at most 3^n, so this is an exact dynamic program for this transformation class, not a search with a cutoff. It is not an algorithm for the unrestricted cube maximum. Recovering an optimizer requires storing only one choice per face. Terminal work over all faces is at most 4^n subset evaluations, since sum_C 2^(dim C) = (2+2)^n. Direction/square counts and the evaluation of each subset take an additional polynomial and input-processing factor. The m>=2 constraint matters for using the fixed global parity half-row formula.

Let A(C) be the expected terminal score at independent half retention. Four times its value is

    4 A(C)=2V sum_{i in J} (2e_i(C)-2^(m-1))
             -D sum_{i<j in J} z_ij(C).

In particular 4A(root)=DV. Put M(C)=H(C)-A(C)>=0, and define the signed cost of querying i in C by

    c(C,i)=A(C)-A(C_i0)-A(C_i1)
      =[2V(2e_i(C)-2^(m-1))-D sum_{j in J, j!=i} z_ij(C)]/4.

Here each unqueried original edge and each vacancy not using i belongs to exactly one child; the ambient half-row capacities for each unqueried direction add. Thus the Bellman equation for price debt is

    M(C)=max(T(C)-A(C), max_i (M(C_i0)+M(C_i1)-c(C,i))).

For any admissible tree with leaf choices S_C, its exact regret relative to the adaptive optimum is the nonnegative sum

    H(root)-sum_leaf L_C(S_C)
      =sum_internal [H(C)-H(C_i0)-H(C_i1)]
        +sum_leaf [H(C)-L_C(S_C)].

This is a telescoping identity; each summand is nonnegative by the recurrence. In particular, one can use the stronger computable cap H(root) for comparisons **between outputs of adaptive trees rooted at the entire original cube**. It cannot replace the global cap in comparisons with a repeated-leaf embedding, since that embedding need not be in this closure. This distinction prevents a false strengthening of the earlier transcript covariance argument.

If B is the unrestricted maximum of surplus-minus-price, then H(root)/(2EV)<=B. Hence the relative gap theta=4(B-delta/4)/delta is at least (4H(root)-DV)/(DV). Exact finite DP provides a certificate of a lower bound on the price gap even when whole-row subsets alone yield a much weaker lower bound. The unrestricted task would require a nonvanishing lower bound on this ratio uniformly along a hypothetical near-optimal positive-surplus sequence, or another route; the recurrence itself gives no such bound.

## Replay

The companion integer program enumerates all square-free labelled Q3 graphs, deterministic greedy Q4 and Q5 graphs and single-edge deletions, and the named 55-edge Q5 witness. It evaluates every admissible face and selector for eligible positive-surplus positive-vacancy inputs, independently compares the exact attainable score sets for dimensions at most four, checks the half-retention mean and split drift, reconstructs literal optimal fixed-row and adaptive graphs, and checks telescoping regret on sampled trees. All computations are integer (safe-integer check for each score; masks BigInt). The resulting JSON records actual strict improvements if any. It makes no assertion of unrestricted optimality, a 683-edge witness, or a solution to Erdős 86.
