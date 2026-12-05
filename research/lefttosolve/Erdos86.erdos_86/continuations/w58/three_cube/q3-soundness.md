# A nine-test, three-dimensional certificate for Erdős 86

For every square-free spanning subgraph H of Q_n with n≥3, write ρ=e(H)/(n 2^(n−1)). The finite certificate and the double count below give

    ρ ≤ 31/50 + 5943/[5000(n−2)].

Thus ρ<5/8 for n≥240, since 5943/5000<238/200. In particular this verifies the conclusion of the registered conjecture for each ε>3/25, once n is large enough in terms of ε. The formal reduction Erdos86.erdos_86.R2 records an unconditional 0.63 threshold for n≥10000. The certificate here is weaker asymptotically than Baber's published flag-algebra bound of approximately 0.60318. The unrestricted half limit remains open in this work. This particular small certificate was found by linear optimization and tested independently with exact integers.

## Definitions

An oriented *ambient* base edge consists of a uniformly random vertex x and direction i, with y=x⊕e_i. The edge may be present or absent in H. Let t be its membership bit, and for j≠i set

    s_j = 4·1_H(x⊕e_j,y⊕e_j) + 2·1_H(x,x⊕e_j) + 1_H(y,y⊕e_j).

These three bits distinguish eight states for the face attached to the oriented edge. Reversing the edge exchanges the two low bits in each state.

The file q3_certificate.json specifies nine triples (b_l,w_l,f_l), where b_l is a base membership bit, w_l is a nonnegative integer, and f_l is an integer-valued list of length eight. Define

    G(t,a,b) = Σ_{l such that b_l=t} w_l f_l(a) f_l(b).
    D = 10000.

This Gram matrix is symmetric in its two state arguments. Reversing both states simultaneously preserves G, directly from the nine tests (each listed f is symmetric or antisymmetric under swapping the low bits). The largest diagonal entry over both types and all states is G(0,1,1)=G(0,2,2)=11886.

## Finite local inequality

Given a labelled square-free Q3 graph J, choose a uniform ambient base edge of this cube. For its remaining two distinct directions write a,b for their states relative to either orientation. Define L(J) as the edge density of J plus the mean of G(t,a,b)/D over its twelve base edges. The complete enumeration gives

    L(J) ≤ 31/50.

The independent Python verifier represents edges by unordered endpoint pairs and uses all nine features directly. It tests all 4096 labelled subgraphs and rejects the 1194 containing a full face. The check uses no presumed orbit classification. The empty graph is the unique maximizer. The Lean development stores a shifted nonnegative lookup G+8000, binding the table to the features with a separate finite equality. It evaluates all labels in batches of 128. For twelve base edges, the bound becomes

    D·e(J) + Σ_{base edges}(G+8000) ≤ 170400.

Indeed 12D·31/50 + 12·8000 = 170400. The vertex labels are three-bit integers, and the 12 bit positions are the edges in lexicographic order of the ordered endpoints x<y. The source generator lists each pair and derives its other six edges from bitwise exclusive-or. The Python verifier independently checks the numerical bound without importing the generator.

## Double count in Q_n

Choose a uniform coordinate Q3, by selecting three directions and fixing all other bits uniformly. Then choose a uniform orientation of a uniform ambient edge in the Q3, and order the other two directions uniformly. The same distribution results by first selecting the oriented edge uniformly in Q_n and then choosing two *distinct* directions j,k other than its direction i. For each such tuple of edge, j and k there is a unique containing coordinate Q3 with these directions, and every Q3 has 8·3·2=48 such tuples. Reorienting the edge or interchanging j,k does not change the Gram value. The expected density of the induced Q3 is ρ: the base edge marginal in this experiment is uniform. Every induced Q3 is square-free, so the local inequality yields

    ρ + E G(t,s_j,s_k)/D ≤ 31/50.

For a fixed oriented base edge there are m=n−1 eligible directions. The sum over all ordered pairs, allowing repetitions, is

    Σ_{j,k}G(t,s_j,s_k) = Σ_{l:b_l=t} w_l (Σ_j f_l(s_j))² ≥ 0.

Subtracting the diagonal terms bounds the ordered distinct-pair sum from below by −11886m. There are m(m−1) such pairs. Therefore its conditional mean divided by D is at least −11886/[10000(n−2)]. Averaging over oriented edges proves the stated bound.

## Reproduction and verification status

Run python verify_q3.py in this directory for the independent exact local enumeration; its checked output is q3-check.json. Run python emit_q3.py to regenerate Q3Certificate.lean. Search used floating point solely to select integer features and coefficients. Verification uses only the integer certificate, and the displayed double count applies to arbitrary labelled graphs. A Lean check of the local enumeration, the scalar inequality, and an end-to-end binding to the graph-theoretic statement are distinct milestones; only a zero-exit checker receipt identifies a completed Lean milestone.
