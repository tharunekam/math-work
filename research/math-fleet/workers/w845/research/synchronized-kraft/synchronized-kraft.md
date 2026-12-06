# Periodic modulo-four completions in the nine-leaf Kraft family

Every finite integer-flat nine-row prefix extends, with **all its original raw signs**, to a periodic nine-row product avoiding residue 2 at every degree. Within the synchronized nine-leaf construction defined below the least admissible period parameter for this modular conclusion is 20160. Integer flatness of the periodic tail remains open.

## The finite blocks and the infinite rows

Choose positive depths d_w with Σ 2^(−d_w)=1 and let m_w=K/(w 2^d_w) be integers. For each w from 1 through 9 take an arbitrary polynomial A_w with m_w consecutive coefficients in {−1,+1}, starting with +1. Write P=∏ A_w(X^w). Its degree is K−45. The dyadic intervals of lengths 2^(−d_w) form a complete binary prefix tree: process lengths in decreasing order and place them consecutively in [0,1]; each start is divisible by its interval length. Assign the root the signed series 1/(1−z). At each internal node with assigned signed series V use left child 1/(1+z) and right child (1+z)V(z²). Both children have all coefficients ±1 and their product is V(z²). Reading this identity upward gives ∏ V_w(X^(w m_w))=1/(1−X^K). The nine requested raw rows are A_w(z)V_w(z^m_w). They keep all m_w block coefficients and have signs at every multiplicity. Their product P/(1−X^K) repeats the coefficients of P, filling the remaining positions with zero.

This synchronized construction lets an internal merger use a common multiple larger than the least common multiple. It is a specific family of such mergers. It and the least-common-multiple-only construction may produce different kernels.

## Completion of any finite flat prefix

Choose a positive integer s with h<315s, put M=10080s, K=2M, and take m_1=M. For weights 2 through 9 take s times the lengths

    1260, 105, 630, 63, 210, 45, 315, 35.

Their weighted endpoints, in units 315s, are 8,1,8,1,4,1,8,1. These sum to 32 and are powers of two, so together with the first block they give the stated Kraft lengths. All weighted endpoints exceed h. Fill these eight blocks with the desired raw signs up to degree h. The even-length weight-two block has enough free room to impose A_2[m_2−1−j]=−A_2[j] for every j<m_2/2. Thus Q=∏_{w=2}^9 A_w(X^w) satisfies Q(1)=0. Write Q=(1−X)S, where deg S=M−45. Over F₂ put D=∏_{w=2}^9(1+X^w). Then DQ=∏(1+X^(w m_w))=1+X^M by Frobenius and the endpoint sum.

A binary polynomial C of degree at most M−45 determines E=DC modulo two, with coefficients chosen in {0,1} and degree at most M−1. Put A_1=(1+⋯+X^(M−1))−2E. Then

    A_1 Q ≡ (1−X^M)S − 2(1+X^M)C modulo 4.

Since the two copies have disjoint degree ranges, this avoids residue 2 precisely when C_j≡S_j/2 modulo two at every even S_j. To honor the prescribed first row, impose E_j=(1−A_1[j])/2 through h, including E_0=0. The unit D(0)=1 determines the associated C_j there recursively. At any even S_j the displayed identity and flatness of the original prefix give S_j−2C_j≡0 modulo four, so the imposed values are consistent. Choose the remaining C_j by the even-S condition and arbitrarily at odd S_j. All nine given row prefixes persist. For instance the program uses zero at unprescribed odd positions.

For the public degree-135 witness and s=1, exact integer multiplication of all nine finite blocks gives 20,116 coefficient positions, including 10,396 even coefficients, with zero instances of residue 2. The first coefficient outside {−1,0,1} is −17 at degree 136. The largest absolute coefficient is 435132840926828. This example identifies the distinction between the modular conclusion and the original integer question.

## Minimal synchronized parameter

The odd part of K must be a multiple of lcm(1,3,5,7,9)=315. If v₂(K)=v, then each 2^(−d_w) is at least 2^(v₂(w)−v). Their sum is one, while Σ_{w≤9}2^v₂(w)=21. Hence v≥5. The only candidate K<20160 is 10080. At K=10080 the leaf endpoints have form 315u_w with u_w in {1,2,4,8,16}, w|315u_w, and Σu_w=32. There are exactly 459 labeled profiles.

For each profile let B=∏(1+X^w+⋯+X^(w(m_w−1))) be the unsigned kernel, and let Q_w be its cofactor with factor w omitted. Negating block bits changes B modulo four by 2Σ X^(wj)Q_w over the selected positions j=1,…,m_w−1. A certificate is a set T of even-B coefficient indices, with Σ_{n∈T} B[n]/2 odd, that annihilates each column X^(wj)Q_w modulo two. Summing the putative zero-at-even output equations over T is a contradiction. All 459 profiles have certificates, using 38 different masks of maximum index between 1943 and 5043. The independent bit-sliced checker verifies all 1,263,519 raw-variable columns and recomputes every profile by the endpoint equation. The discovery solver uses different arithmetic, ordinary coefficient arrays and binary row elimination.

## Reproduction

    node synchronized-lift.js public-135-input.json 135 1
    node verify-minimum-kraft.js minimum-kraft-duals.json
    node discover-minimum-kraft.js

The first command fixes every block sign and directly multiplies the integer polynomials through full degree by signed Kronecker substitution. Its independent ordinary convolution also checks the entire degree-135 input. The finite minimum certificate applies to the synchronized nine-leaf block family. It does not assert a minimum period for all periodic signings.
