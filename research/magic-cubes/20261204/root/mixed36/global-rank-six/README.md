# Exact rational rank and all 64 global squareclasses

Put N=721·35929·35208=912056515272. The curve E given by V²=U³−432N² is rationally isomorphic to the corresponding curve with k=N/6³=4222483867 via (U,V)=(6²X,6³Y).

## Three-isogeny bound

Elkies and Rogers, *Elliptic Curves x³+y³=k of High Rank*, §3, p. 5 (2004), construct a matrix over F₃. Its columns are the prime powers in cube-free k. For each prime q|k with q≡1 modulo 3, an off-diagonal entry is the cubic character of its column’s prime power in F_q. Each diagonal entry makes its row sum zero. If k≡±1 or 0 modulo 9, a further cubic-character row modulo 9 is required. The rank bound, including the adjustment for 3-torsion on the isogenous curve, is rows+columns−2 rank(A)−1. [Elkies–Rogers, §3](https://arxiv.org/pdf/math/0403116#page=5)

Here k=7·19·31·61·103·163≡1 modulo 9. The program obtains each cubic logarithm by enumerating powers of the least primitive generator of the appropriate unit group, then reducing the ordinary logarithm modulo 3. The generators at 7,19,31,61,103,163,9 are 3,2,3,2,5,2,2. The unreduced logarithms at 9 are (4,0,2,4,2,0). In the displayed prime order the matrix is

    0 2 1 2 2 2
    0 1 0 2 0 0
    1 1 2 0 2 0
    1 2 2 2 2 0
    1 2 0 0 1 2
    1 2 0 0 1 2
    1 0 2 1 2 0

The upper-left 3×3 minor has determinant −1. Three right-kernel vectors are (0,0,1,0,2,2), (0,1,0,1,1,0), and (1,0,0,0,1,2). Their first three coordinates are independent. Thus the matrix has exact rank 3 and E(Q) has rank at most 7+6−2·3−1=6. Enumerating all 729 input vectors separately gives exactly 27 kernel elements.

## Rational rank and parity

For M in the ordered list 342,5208,618,11742,12696,15000, take the point with U=12N/M and V=12N√(3M(4N−M³))/M². The verifier checks each exact square and each curve equation. At the six good-reduction pairs (p,e)=(17,11),(29,19),(37,11),(37,27),(41,6),(53,48), the element e satisfies e³=432N². The quadratic character of U−e is the evaluation of the standard two-descent map; at infinity its value is 1 and at (e,0) its value is the squareclass of 3e². The usual chord identity gives a homomorphism. All six chosen generators give units at all six tests. The program checks their quadratic classes directly against enumerated square tables. Their binary columns are 44,52,46,29,21,28 with the first test as the lowest bit. The 64 subset sums have 64 different signatures.

With the already certified trivial rational torsion, the six mod-two independent points are integrally independent. The upper and lower bounds coincide, giving rank E(Q)=6 and E(Q)/2E(Q)≅(Z/2)⁶. Every parity class has exactly one subset representative. The six points generate a finite odd-index subgroup. Determining its odd index requires additional information.

## Kummer images

Let α³=N/54=16889935468 and θ=108α². Then θ³=432N² and K=Q(θ)=Q(α). The cubic is irreducible since v₇(432N²)=2. The global Kummer homomorphism is δ(O)=1 and δ(P)=[U(P)−θ] in K×/K×² at an affine rational point. A rational chord through three points yields the square of its line value at θ when the three U−θ factors are multiplied. The pullback along each embedding θ↦e modulo p agrees with the quadratic tests above on the unit generators. Every δ(P) is the product for one of the 64 subsets because δ kills doubles. Distinct subsets have distinct unit signatures and hence distinct global squareclasses. In particular, for μ=M/6 one has

    [U_M−θ] = [108α²(α−μ)/μ] = [3μ(α−μ)].

Thus all global Kummer images, including the identity, are exactly the 64 products of these six factors.

Run `node verify.cjs` and compare its output to `receipt.json`. The six points and earlier rational torsion certificate are in the sibling `elliptic-six-box` packet.
