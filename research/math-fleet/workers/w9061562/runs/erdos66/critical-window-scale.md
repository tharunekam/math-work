# The limiting scale of the dense interval construction

Fix c>0. Write r_A(n) for the ordered count of pairs of nonnegative integers in A with sum n. Let H be any nondecreasing function tending to infinity, with H(x)≤log x eventually, and slowly varying in the sense that H(tx)/H(x)→1 for each fixed t>0. All logarithms are natural.

There is one set A and an infinite sequence of disjoint intervals [U_j,V_j] such that

    V_j ∼ U_j² / (4 log U_j H(U_j)),      U_{j+1}/V_j → 2,
    sup_{U_j≤n≤V_j} |r_A(n)/log n − c| → 0.

For the same A, for every fixed δ∈(0,1), the error |r_A(n)−c log n| stays bounded by a constant depending only on c and δ on U_j≤n≤U_j^(2−δ), for all sufficiently large j. These are ordinary mathematical statements.

## Choice of scales

Use the construction and notation of almost-quadratic-windows.md with a frozen horizon Y, an old set O, a consecutive seed P=[Y+1,Y+W], and independently choose one point per mass-one stratum in B above Y+W. Replace only the parameters by

    L=log Y,        W=floor(Y/H(Y)^(1/4)),       U=2(Y+W)+1,
    V=floor(Y²/(L H(Y))).

The mixed representations from P and B still give c log n+O_c(1) uniformly on [U,V]. Each stratum point probability is at most p=C_c L/W. For unordered pairs of distinct sparse points at any fixed target n≤V, the factorial tail bound is (e n p²/t)^t. Here Vp²≤C'_c L/sqrt(H(Y)). Set t=ceil(12L/log H(Y)). For large Y, log(t/(e Vp²))≥(1/3)log H(Y) because log log H=o(log H). Thus the tail is at most exp(−4L). A union over at most Y² targets succeeds, and t/L→0. There is at most one diagonal contribution per target.

At the end of the stage, the old set, seed and stratum choices together contribute at most O_c(Y+V L/W)=O_c(Y) points. Since V=Y^(2−o(1)), the next stage starts with at most V^(1/2+o(1)) old elements. The old–sparse expectation is at most |O|p=Y^(−1/2+o(1)), so the fixed threshold six and union bound from the previous proof still apply. For each 2≤k≤sqrt L and n≤W^(2−1/k), the bound n p²≤Y^(−1/(2k)) also still holds. Imposing the previous 8k threshold gives the claimed bounded error on each fixed smaller power. The mixed count is computed after stabilizing membership, so later stages do not change any of these estimates.

Now U/Y→2. Monotonicity and slow variation at fixed multiples give H(U)/H(Y)→1, proving the endpoint formula. With Y equal to the previous V, the union of the guaranteed windows still has lower natural density 1/2 and upper natural density 1. Its harmonic complement through N is (1+o(1))log log N: log(U/Y)=log 2+o(1), while log log V−log log Y=log 2+o(1), and a partial stage contributes a bounded amount. More precisely, the additional harmonic mass beyond log log N equals the sum of log(1+H(Y)^(−1/4)) over completed stages, up to O(1). Indeed each log log increment is log 2+O(log L/L), the L grow geometrically, and flooring the seed has summable effect. An arbitrarily slowly growing H may yield an unbounded correction.

For a specified H one can tune W=floor(Yw_j) using the same stage horizons Y=Y_j. The proof needs w_j→0 and H(Y_j)w_j²→∞; for instance the sparse factorial threshold can be chosen as ceil(12L/log(H(Y_j)w_j²)). The harmonic complement then equals log log N+O(1) if Σ_j w_j<∞. Such a choice exists exactly when Σ_j H(Y_j)^(−1/2)<∞: necessity follows from w_j sqrt(H(Y_j))→∞, and sufficiency by multiplying the summable sequence H(Y_j)^(−1/2) by a positive factor tending to infinity slowly enough to retain summability. For example H(Y)=(log log Y)^(2+ε), ε>0, permits w_j=(log log Y_j)^(−1−ε/4). The criterion describes these scale choices and estimates.

## A converse for this particular method

Consider any sequence of stages with V→∞, U≤V/4, a nonempty seed P⊂[0,V/8] of cardinality W, and a disjoint set of nonnegative summands B. Let m(n) count both orientations of P–B pairs and let r_B count ordered self-pairs. Suppose that for some fixed a>0, m(n)≥a log V for all integers n∈[V/4,V/2], and r_B(n)=o(log V) uniformly on [V/4,V]. These hypotheses hold for the construction above.

Set B'=B∩[V/8,V/2]. Every partner from B counted in the specified mixed range lies in B'. Summing m(n) over that range gives at most 2W|B'| and at least a constant times V log V. Hence |B'| is at least a constant times V log V/W. Every ordered pair from B' sums into [V/4,V]. Consequently

    (V log V/W)² ≪ |B'|² ≤ ∑_{V/4≤n≤V} r_B(n) = o(V log V).

It follows that V log V=o(W²). In particular, if W=O(U) and log V is comparable to log U, this mechanism requires V=o(U²/log U). The construction approaches that scale with an arbitrarily slowly growing divisor. The converse assumes a negligible self-convolution of B and does not restrict constructions that use it to supply part of the main term.

The all-integers obstruction persists: at 2Y+W+1 the seed alone contributes W ordered representations, so this A has infinite normalized limsup. There is no registered Erdős 66 proof in this note.
