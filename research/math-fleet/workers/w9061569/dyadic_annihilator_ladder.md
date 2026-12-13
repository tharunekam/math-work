# Dyadic divided-evaluation Krylov ladder (G26)

This advances the binary-Krylov/mod-four checkpoint. The result is a general finite necessary condition on integral symmetric adjacency matrices, and a strict separation on an actual consecutive-degree nearest-band C4-free graph. It does not prove a universal forbidden order.

## 1. Exact divided-evaluation spaces

Let A be an N by N integer matrix and B its reduction modulo 2. For k>=0 let

    J_k={f in Z[X] : f(A) is entrywise divisible by 2^k},
    V_k={ (f(A)/2^k) mod 2 : f in J_k}.

J_0=Z[X]. Each J_k is an ideal, V_k is an F2-linear space of matrices invariant under multiplication by B, and V_(k-1) is contained in V_k (double the representing polynomial). Let I_k be the image of J_k under coefficient reduction modulo 2. It is a nonzero ideal of F2[X] since the monic integral characteristic polynomial belongs to J_k. Its monic generator is m_k, of degree b_k. Set f_0=m_0=1 and V_(-1)=0.

**Theorem.** There exists a monic integer f_k of degree b_k in J_k reducing to m_k. Moreover,

    J_k = (f_k) + 2 J_(k-1)  (k>=1),
    dim_F2 V_(k-1) = b_k.

For the next stage put R_k=(f_k(A)/2^k) mod 2. The class of R_k in the quotient of the binary matrix space by V_(k-1) has a cyclic annihilator h_k, the monic generator of {h in F2[X]: R_k h(B) in V_(k-1)}. Then

    m_(k+1)=m_k h_k,
    V_k=V_(k-1)+span{R_k B^j:j>=0},
    b_(k+1)-b_k=deg h_k,   h_k | m_1.

The formulas include k=0, with the first stage just ordinary binary matrix-power Krylov elimination. The quotient is well-defined because V_(k-1) is B-invariant. For k>=1, m_1(B)=0 so h_k divides m_1. This is a *single cyclic elimination per modulus*, not enumeration of possible coefficient digits.

Proof: at the binary stage the first dependence of I,B,B²,... constructs monic f_1 and a basis of V_0 represented by integral polynomials of degree <b_1. Inductively assume f_k and a basis of V_(k-1) represented by g in J_(k-1) of degree <b_k. For any f in J_k the residue is a multiple of m_k, hence f=f_k H+2g with g in J_(k-1). This proves the ideal equality. Dividing this equality by 2^k after evaluation proves the formula for V_k.

For f in J_(k+1), use the same decomposition. The extra congruence is exactly R_k H(B)+(g(A)/2^(k-1)) mod2=0. Thus H mod2 is a multiple of h_k. Conversely choose a monic integral lift H of h_k, and subtract 2g where g is a linear combination of the existing basis representatives to cancel the residual R_k h_k(B). Such a g has degree <b_k. The resulting f_(k+1)=f_k H-2g is monic of degree b_k+deg h_k and belongs to J_(k+1). The first deg h_k cyclic residues are independent modulo V_(k-1), and span the quotient by the monic recurrence. Adjoin their representatives f_k X^j to the doubled prior basis, keeping every degree <b_(k+1). This proves the induction and dimension identity, including the possible zero-dimensional quotient.

Thus b_k is the exact least degree of a monic annihilator modulo 2^k, not just a bound from diagonal congruences. For a symmetric integer adjacency matrix, let s denote its number of distinct real eigenvalues. Its monic rational minimal polynomial is integral, so

    b_1 <= b_2 <= ... <= s.

If s independent columns among vec(I),...,vec(A^(s-1)) have an s by s minor of nonzero integer determinant Delta, then for k>v_2(Delta), b_k=s: any lower monic annihilator could be multiplied by X to degree s-1, and its integral coefficient vector with last entry 1 would yield an impossible relation modulo 2^k on that minor (multiply by its adjugate). In particular there is eventual exact recovery of s. A plateau b_(k+1)=b_k need not certify stabilization.

## 2. Exact counts and factor budget

For any t>=0 the number of monic polynomials of degree t modulo 2^k annihilating A modulo 2^k is zero when t<b_k, and otherwise exactly

    2^(sum_{i=1}^k (t-b_i)).

Indeed the binary residue has 2^(t-b_k) choices (monic multiples of m_k). For each choice take a monic lift of degree t by multiplying f_k by a monic lift of the quotient. The other lifts of degree t are obtained by adding 2g, with deg g<t and g in J_(k-1), modulo 2^(k-1). The same argument on nonmonic polynomials of degree <t gives 2^(sum_{i=1}^{k-1}(t-b_i)) possibilities. This proves the count. It also shows why brute-force digit enumeration can be replaced by the quotient-ladder computation.

The reduction of any integral monic exact annihilator must be divisible by m_k for every k. In the remaining quadratic-principal six-eigenvalue case, if b_k>6 there is no candidate. If b_k=6, the reduction of the rational minimal polynomial must be exactly m_k, and it must have a monic degree-two divisor. More generally the total degree of irreducible binary factors of m_k of degree >=3 cannot exceed 4 (none can be contributed by the principal quadratic). This restriction supplements, not replaces, the earlier binary degree-Krylov restriction.

## 3. Strict actual nearest-band separation

Consider graph6 Iu?gqWcCg on labels 0..9, with edges
01,02,03,13,17,25,28,36,39,45,46,47,57,58,69,89.
Degrees are 3 at eight vertices and 4 at two vertices. Every pair has at most one common neighbor; therefore it is C4-free with minimum degree 3 and order 10=3²+floor(3/2).

Exact least monic degrees at moduli 2,4,8,16,32 are (4,5,7,7,7). For example, the constructed monic lifts at moduli 2,4,8 are X^4, X^5-2X^3, X^7-2X^5. The degree-six annihilator counts are (4,8,0), so the entire *full matrix* mod-four test accepts this graph, but mod eight rejects it. It is not merely a separation from the earlier two-diagonal test.

Here is a direct independent certificate, using the four entries (0,4),(0,9),(0,0),(5,5). In columns j=0,...,6 their exact walk values are

    0  0  0  3   6  34   88
    0  0  1  3  10  34  104
    1  0  3  2  16  28  124
    1  0  4  4  24  48  192

The weighted combination (1,5,-3,-5) yields

    -8  0  -24  -8  -112  -120  -724.

The first six entries are zero modulo eight, the last is four modulo eight. Applying this linear functional to a hypothetical monic sextic annihilator contradicts 4 != 0 modulo eight, for *any* coefficient lift. Lower degree is excluded by multiplying by X. Exact characteristic factorization is

    X (X-2) (X+2)^2 (X²-2)^2 (X²-2X-4),

so the graph has exactly seven distinct real eigenvalues. Four other labeled 10-vertex controls found by deterministic greedy C4-free sampling share the degree ladder and rejection; an independent NetworkX isomorphism check confirms all five labeled controls represent one isomorphism class.

## 4. Exact audit and limits

The local Python divided-evaluation algorithm and independent exhaustive digit enumerator were run twice, byte-identically. On 206 actual C4-free graph executions (atlas and additional labeled controls), 1030 bounds were checked against exact squarefree characteristic-polynomial degree; all 206 reached their exact degree by modulus 32. There were 501 independently enumerated count comparisons, 20 strict degree increases from mod four to mod eight, one increase from mod eight to mod sixteen and one from mod sixteen to mod 32. Seven graph executions admit a sextic modulo four but none modulo eight, including five labeled nearest-band controls. Some controls overlap/isomorphic. No large near-band witness is asserted.

Audit source SHA256 aea75796e034ee81278132b9f58caf1422f46977f1350d06b5b2a91638e9af0c; result SHA256 2ad8fdb6d0cabe04b0fc7ab8f9ca78c4eb587be3797c3d715f6a52fc3496e9a3. Exact source and result are archived under regular/erdos552_dyadic_annihilator_audit.py and .json; both immutable Git blob hashes matched the local executed bytes. The general ladder and factor-budget proof is mathematical; the strict checker separately audits the integer lifting identity and the explicit graph matrix certificate. No external novelty claim, no universal nonexistence claim and no prize submission.
