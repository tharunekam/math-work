# Optimal ternary diagonal completions of the critical Paley graph on 17 vertices

Write A for the 0/1 adjacency of P(17), with zero diagonal. At a modulus m≥2, a diagonal vector d is optimal when the minimum rational rank of an integer matrix congruent to A+diag(d) is as small as possible over all d. This definition allows a directed integer lift. The symmetric Smith lifting theorem in [sharp-modular-lift.md](sharp-modular-lift.md) gives the same minimum with a symmetric lift.

For every h≥1, the optimal rank at modulus 3^h is **13**. The number of optimal labelled diagonal residue vectors is **4,216 at h=1 and 4,148·3^{7(h−1)} at every h≥2**. In particular at modulus 9 there are 9,071,676 optimal diagonals. Together with the dyadic theorem this gives the exact rank for every modulus m=2^a3^b≥2. It is 13 if b>0, eight for m∈{2,4}, and nine for m=2^a with a≥3.

The original W16 ternary diagonal census enumerated all 129,140,163 vectors over F₃ in 952,095 affine orbits and first established the base-field minimum and the 4,216 optimal diagonals in 36 orbits. Its two Gaussian rank routines were independently implemented. The present calculation replays the bit-row enumeration, determines the first lifting obstruction for each optimal orbit and counts all higher powers. The prior record also contains the real rank-nine result and the characteristic distinction. [Original W16 census and manuscripts](https://github.com/tharunekam/math-work/tree/13ff375d26709ba8ee92c6c9354f9c6a834b3829/research/lefttosolve/Erdos77.erdos_77/checkpoints/binary_local/induced-rank-edits).

## The local diagonal lifting test

Fix a prime p. Let C=A+diag(d) over F_p have rank r, with a principal r×r unit minor on indices I. Order I first and write the symmetric matrix in blocks P, B, Bᵀ, D. Set S=D−BᵀP⁻¹B. Over any Z/p^h in which P reduces to this minor, row and column operations split off P. Consequently there is an integer lift of rank at most r precisely when S=0 modulo p^h. Necessity also follows from the bordered (r+1)-minors det(P)·S_ij; sufficiency follows from Smith lifting. Reduction modulo p already requires rank at least r.

Let K be the n×(n−r) matrix with top block −P⁻¹B and bottom block I, evaluated modulo p. Its columns form a basis of ker C. Write Φ(t)=Kᵀdiag(t)K in the upper triangular coordinates of symmetric matrices; there are c=(n−r)(n−r+1)/2 coordinates. If the rank-r condition holds modulo p^h, increase the diagonal by p^h t. Modulo p^{h+1} the new Schur complement is
$$S+p^h K^T\operatorname{diag}(t)K.$$
Indeed the inverse of P+p^h T equals P⁻¹−p^hP⁻¹TP⁻¹ at this precision: terms with two copies of p^h vanish since 2h≥h+1. The diagonal variation of D supplies the other block. Choose any lifts of the current residue entries to form S; changing those choices translates the linear system without affecting its solvability or number of solutions.

Thus the next digit exists exactly when −S/p^h belongs to im Φ. Every successful current residue branches into p^{n−rank Φ} choices, with Φ depending only on the base residue. When Φ is onto, every choice lifts at every subsequent precision. If a singular base residue has its first obstruction outside im Φ, it contributes no diagonals at any h≥2.

## The finite orbit computation

The 136 maps x↦ax+b on F₁₇ with a a nonzero square preserve each adjacency bit. The code exhausts ternary digit vectors modulo this explicitly enumerated action and checks the number of orbits against Burnside. In every optimum orbit ordinary scalar elimination also verifies r=13. For its pivot columns I, the corresponding principal block is nonsingular: the four remaining coordinates parametrize the kernel, so a vector supported on I that is orthogonal to every I-column is orthogonal to every column and must be zero. The certificate program inverts that block independently modulo 3 and 9. For each representative it forms all 10×17 coefficients of Φ and the ten first obstructing digits from S modulo 9. Ranks are invariant under graph automorphisms and replacement of the kernel basis.

| Base classes | Labelled choices | Rank of Φ | Rank after adjoining S/3 | Optimal lifts per diagonal mod 9 |
|---|---:|---:|---:|---:|
| 35 smooth orbits | 4,148 | 10 | 10 | 2,187 |
| One obstructed orbit | 68 | 9 | 10 | 0 |

An obstructed representative, ordered by vertices 0,…,16, is (1,1,2,0,1,0,1,1,0,1,0,2,1,1,0,0,0). With I=(0,…,11,14), the ten entries of S/3 are (2,0,2,2,2,2,2,0,1,0) in upper triangular row order on the remaining four coordinates. The 36 representatives and all finite ranks are recorded in the [orbit receipt](paley17-ternary-orbits.json); [the executable census](paley17_ternary_orbits.js) regenerates them. Since the field-level minimum is 13, no other base residue can yield an integer lift of rank 13. This proves the count at every h.

As a direct high-precision check, start with (2,2,2,0,1,2,1,1,0,0,1,0,0,0,0,0,0), principal indices 0,…,12, and use the first ten diagonal positions as ten independent derivative columns. Set the other seven new digits to zero and solve the resulting 10×10 system at each precision. The [direct Schur checker](paley17_ternary_lift.js) verifies every stage through 3^128, checking both the Schur vanishing and the explicit kernel identity. [Selected lifted diagonals](paley17-ternary-lift.json).

For coprime m₁,m₂, the minimum rational rank at modulus m₁m₂ is the larger of the two local minima. The lower bound is reduction. For the upper bound combine locally optimal diagonals by CRT, apply the symmetric Smith lifting theorem, and use the maximum of the local generator counts. This gives the claimed mixed moduli. The 3-adic limiting branch has integral entries and exact Q₃-rank 13; the counts concern integral residue diagonals. They allow no deduction about an independent optimization over arbitrary nonintegral Q₃ diagonals.
