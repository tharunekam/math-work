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

## A stronger alternative for distinct maximal gaps and their limiting locations

On each of the typical growing-band scales let I₁,...,I_q be the intersections with [T,3BT] of all maximal gaps that contain a run of the indicated length g≈LT^(2/3) inside some selected W_s. Write ℓ_j for the integer cardinality of I_j. Then, with absolute-to-the-construction constants,

    sum_j (ℓ_j+2H+1)^(2/3) ≥ c₅ T^(2/3),                    (3)
    q ≥ c₆ (T/(G_max+2H+1))^(2/3).

Indeed every good center is within H of some I_j. For an arbitrary interval I of integer cardinality d between H and (3B+3)T, choose the lower prefix P_d=A∩[0,min(d,floor(T/2))]. It is disjoint from Q and has at least c_B d^(1/3) elements for all sufficiently large scales uniformly in this range. Adding P_d to centers in I produces distinct integers, all in an interval of cardinality at most 2d. Thus I contains at most C_B d^(2/3) pair centers. Apply this with I the H-enlargement of each clipped gap and sum. There are at least cT^(2/3) good centers. This proves both inequalities.

In particular, if q≤R and R is small compared with (T/H)^(2/3), a genuine maximal gap must contribute at least c T/R^(3/2)−2H−1 consecutive missing integers inside the shell. Thus a bounded number of maximal gaps forces one of macroscopic length. If all shell gaps are o(T), the number of distinct maximal gaps of length at least cLT^(2/3) tends to infinity on these scales. Concavity also yields sum_j ℓ_j ≥ c T/sqrt(q)−(2H+1)q, complementing the direct union-length lower bound when q is small.

More geometrically, choose one point x_s of a length-g empty run within each W_s and form the normalized measure ν_k=T^(−2/3) sum_{s∈G} δ_(x_s/T). Its total mass on [1,3B] is bounded below and above by positive constants. For every fixed interval I of normalized length h≤1, the corresponding centers lie within H of the unscaled interval of length hT. The same prefix argument gives ν_k(I)≤C_B(h+(2H+2)/T)^(2/3), uniformly in I. Along any subsequence of typical growing-band scales there is a weakly converging further subsequence. Its limit is a nonzero measure satisfying ν(I)≤C_B |I|^(2/3), by using open intervals and then shrinking their endpoints. Thus the accumulation set of the normalized positions of actual long gaps has Hausdorff dimension at least 2/3 by the elementary mass-distribution principle. This also allows gaps that are themselves macroscopic.

## Sparse neighborhoods of shifted centers from three actual vertices

Take the same band of shells, with a common R satisfying R+H<min_k T_k, and choose P_R=A∩[0,R]. The good centers can also be taken from

    x+y−p,       x≤y in Q_k, p in P_R.

All these centers are distinct by the B₃ property: in x+y+p'=x'+y'+p the unique prefix member on each side identifies p=p', and the positive pair then agrees. If a point z of A is within H of one of these centers, then z>y because x>R+H. For each fixed p, all associated signed triples have x+y−z∈[p−H,p+H], and that signed value is globally injective in the ordered ranks across all shells. Thus the total number of incidences between all shifted centers and the A-points in their H-windows, summed over shells and p, is at most |P_R|(2H+1).

Sampling a shell and then a uniform pair and prefix point therefore gives exactly the same expected normalized occupancy bound O(1/L) on the growing band, since the factor |P_R| cancels. For at least half of the shells, a positive fixed fraction of their ≫T^(2/3)|P_R| centers have at most O(H/(L T^(2/3))) A-points in their radius-H windows. The fractions can be made arbitrarily close to one by increasing the constant in the occupancy bound. In particular one may arrange that, on the indicated shells, a positive fraction of the unordered outer pairs have a positive fraction of *all* prefix points producing sparse translated neighborhoods.

For each such shell, the union of empty runs of length ≥cLT^(2/3) **inside those shifted radius-H neighborhoods** has cardinality at least c T^(2/3)|P_R|. Indeed each good window contributes at least H integers in its long runs, and each integer lies within H of at most 2H+1 distinct integral centers. Greedy selection also gives at least c T^(2/3)|P_R|/H pairwise disjoint sparse radius-H neighborhoods. Taking R to be a fixed fraction of the smallest shell gives |P_R|≫R^(1/3), even when R/H grows exponentially. Enlarging the original pair neighborhoods to radius R could yield large total gap length without this localization; the present result places the runs in the smaller H-windows around actual pair-minus-prefix values.

## A tail bound that occupies a macroscopic fraction of most shells

Fix K≥1 and 0<η≤1/2. There is J=O_(c,C,B)((K+1)/η²) such that in every sufficiently late band L<k≤L+J, at least (1−η)J scales obey the following property: at least c₄ B^(−J/3) T integers in [T,3BT] belong to empty runs of length at least K T^(2/3). Thus for every fixed K a positive fraction of the shell's length is covered, with a quantitative dependence on K, and the specified lower frequency holds in every sufficiently late band.

For completeness, choose k uniformly in this band and then choose an unordered pair uniformly from Q. Write s₀ for the number of A-points within H=B^L of its sum. The signed triples determined by each choice and any of these points give distinct integers in [−H,H], across all shells and all pairs, since every such point is greater than either summand. Since each shell has ≫T^(2/3) pairs, one has E[T^(2/3)s₀/H]≤C₀/J. At least (1−η)J scales each have at least a proportion 1−η of centers with s₀≤2C₀H/(η²J T^(2/3)), by Markov's inequality applied first to all pairs and then to the conditional bad fraction. Take J large enough in terms of K and η; for fixed J and all large L, H/T^(2/3) grows uniformly in this band. Therefore floor(H/(r+1))≥K T^(2/3) for an integer upper bound r on these occupancies. Apply the finite statement with |G|≫T^(2/3), |P|≫H^(1/3), and H≥B^(−J)T, obtaining the claimed length.

These gaps need not recur at the same normalized location on different shells. The argument does not rule out every positively cubic-dense sequence.
