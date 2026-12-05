# The amount of a shell contained in long gaps

The sparse pair-neighborhood estimate in [Multiscale.md](Multiscale.md) gives long empty runs near many pair sums. Different pair sums may use the same gap. A disjoint-prefix packing bounds the local multiplicity of the pair centers and gives a lower bound on the length of the union of long gaps, with each integer counted once.

## Finite statement

Let P,Q be disjoint nonempty finite subsets of an integer B₃ set A, with P⊂[0,H] and H≥1. Let G be a selection of distinct unordered pair sums s=x+y, x,y∈Q, x≤y. Suppose each W_s=[s−H,s+H] contains at most r points of A, where g=floor(H/(r+1))≥1. All intervals are integer intervals. Let U be the union of the empty runs in the W_s whose length is at least g. Then

    |U| ≥ H |G| |P|/(3H+1).

Moreover, at least |G| |P|/(5H+1) of the W_s can be chosen pairwise disjoint. The lower bounds with noninteger right sides use the ordinary real inequality.

Indeed the map (p,s)↦p+s is injective: equality gives two equal triple sums of A; exactly one entry lies in P on each side, so that entry agrees and then the unordered outer pair agrees. Therefore an interval of diameter d contains at most (d+H+1)/|P| selected centers, because adding P puts their |P| translates in an interval of that cardinality. Each W_s has at most r+1 gaps separated by at most r points. Points and empty runs of length less than g occupy at most r+(r+1)(g−1)=(r+1)g−1≤H−1 integers. Hence |U∩W_s|≥H. Each integer belongs to at most (3H+1)/|P| of the W_s by the center bound with diameter 2H, proving the first claim. Greedily choosing centers separated by more than 2H discards at most (5H+1)/|P| candidates per choice, proving the second.

All points counted in U belong to genuine maximal gaps of A of length at least g. If the W_s are contained in a shell J and the longest empty run inside J has length G_max, then the number of distinct long maximal gaps meeting J is at least |U|/G_max. The same maximal gap may meet several of the disjoint W_s, which is why no unconditional count of distinct maximal gaps follows from window disjointness alone.

## Consequence on a growing band of scales

For a hypothetical counterexample fix c,C>0 with cX^(1/3)≤A(X)≤CX^(1/3) for all large X. Choose fixed B with cB^(1/3)>2C and write T=B^k, Q=A∩[T,BT), H=B^L, P=A∩[0,H]. On (1+δ)L≤k≤(3/2−δ)L, 0<δ<1/4, the cited signed-budget estimate gives, on at least half the indices k, at least a constant fraction of the ≫T^(2/3) pair centers with at most r=O(H/(L T^(2/3))) points of A in their H-window. Here H/(L T^(2/3)) tends uniformly to infinity, and |P|≫H^(1/3).

It follows that each such shell [T,3BT] contains at least c₁ T^(2/3)H^(1/3) distinct integers in empty runs of length at least c₂ L T^(2/3). There are also at least c₃ (T/H)^(2/3) disjoint sparse H-windows, each containing ≥H integers in long empty runs. Thus, for any R≥1, either there are at least R distinct maximal gaps meeting this shell and having length at least c₂ L T^(2/3), or one empty run inside the shell has length at least c₁ T^(2/3)H^(1/3)/R. The constants can depend on the original growth bounds, base and δ.

## A tail bound that occupies a macroscopic fraction of most shells

Fix K≥1 and 0<η≤1/2. There is J=O_(c,C,B)((K+1)/η²) such that in every sufficiently late band L<k≤L+J, at least (1−η)J scales obey the following property: at least c₄ B^(−J/3) T integers in [T,3BT] belong to empty runs of length at least K T^(2/3). Thus for every fixed K a positive fraction of the shell's length is covered, with a quantitative dependence on K, and the specified lower frequency holds in every sufficiently late band.

For completeness, choose k uniformly in this band and then choose an unordered pair uniformly from Q. Write s₀ for the number of A-points within H=B^L of its sum. The signed triples determined by each choice and any of these points give distinct integers in [−H,H], across all shells and all pairs, since every such point is greater than either summand. Since each shell has ≫T^(2/3) pairs, one has E[T^(2/3)s₀/H]≤C₀/J. At least (1−η)J scales each have at least a proportion 1−η of centers with s₀≤2C₀H/(η²J T^(2/3)), by Markov's inequality applied first to all pairs and then to the conditional bad fraction. Take J large enough in terms of K and η; for fixed J and all large L, H/T^(2/3) grows uniformly in this band. Therefore floor(H/(r+1))≥K T^(2/3) for an integer upper bound r on these occupancies. Apply the finite statement with |G|≫T^(2/3), |P|≫H^(1/3), and H≥B^(−J)T, obtaining the claimed length.

These gaps need not recur at the same normalized location on different shells. The argument does not rule out every positively cubic-dense sequence.
