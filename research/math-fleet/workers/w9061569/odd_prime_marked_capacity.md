# Marked primitive capacity (G23)

Scope: actual C4-free graph adjacency squares, regular or irregular. This is a mathematical necessary condition, not the Erdős 552(ii) root. It extends the preceding unmarked Witt-capacity criterion, not the earlier G21 rational Krylov reconstruction.

Let F be a finite field of odd characteristic, B symmetric, and suppose B=A^2 with A self-adjoint. A marking is a specified pair v,w with Av=w, so Aw=Bv. For graph adjacency, v=1, w=diag(B) (degrees). Multiple marks may be concatenated.

Construct paired column matrices X=[v,w,Bv,Bw,...,B^(n-1)v,B^(n-1)w] and Z=[w,Bv,Bw,B^2v,...] for each mark, n=dim V. Then AX=Z. Before using primitive capacities, require ker X subset ker Z and X^t Z symmetric (also Z^t Z=X^t B X). The spans of the columns of X and Z are in the B-invariant Krylov span; Cayley-Hamilton gives stability of the last columns. These are the prior forced partial-root equations, now applied in finite characteristic.

Write K_j for a basis matrix of ker B^j and N_j for a basis matrix of ker(B^j X). Define
m_j=rank(K_j^t B^(j-1) Z N_j).
All ranks here are over F. On ker B^j, the primitive form has radical ker B^(j-1)+B ker B^(j+1), and rank b_j. Because A commutes with B, it induces T_j on the primitive quotient, self-adjoint for its primitive form and T_j^2=0. For a column of X N_j, its A-image is the corresponding column of Z N_j, in ker B^j. Pairing these image columns against K_j detects their classes modulo the radical exactly. Thus m_j is the dimension of their span in the primitive quotient and m_j <= rank(T_j).

In a Jordan chain of A of even length 2j, squaring splits it into two length-j chains of B, and T_j maps one primitive generator nontrivially to the other; this contributes rank 1. An odd chain of length 2j-1 or 2j+1 contributes zero rank on W_j since its A-images there are in the primitive radical. Other chains contribute zero. Consequently rank(T_j)=e_j, the count of length-2j root chains.

With o_j the count of length-(2j-1) chains of A, b_j=2e_j+o_j+o_(j+1). By the preceding orthogonal Jordan argument the Witt class of the odd-root chain coefficient form at size 2j-1 equals the alternating tail Witt class W_j=[beta_j]-[beta_(j+1)]+..., whose anisotropic dimension is a_j. Hence o_j>=a_j. The strengthened necessary inequality is

                 b_j >= 2 m_j + a_j + a_(j+1).

At saturated unmarked capacity b_j=a_j+a_(j+1) it forces K_j^t B^(j-1) Z N_j=0, a linear-algebra test on actual degree marks; no unmarked obstruction alone gives that requirement. Minimal odd-chain dimensions simultaneously attain the largest possible unmarked e_j=(b_j-a_j-a_(j+1))/2, by the prior sufficiency proof. The marked inequality is not claimed sufficient for a particular orientation or all prescribed marks.

Exact separating control over F5. In a chain basis take B with chains of lengths 1,2,2,3, all coefficient forms 1, antidiagonal within each chain. Number coordinates 0..7, B sends e2 to e1, e4 to e3, e7 to e6 to e5, and kills e0,e1,e3,e5. A self-adjoint unmarked root exists: use chains e2->e0->e1->0 and e7->e4->e6->e3->e5->0. Let v=e2 and w=e2+2e4+3e1. Then v,w,Bv,Bw are independent, the partial root on their span is consistent and self-adjoint (w^t H w=1=v^t H Bv, w^t H B w=0, higher moments zero), and squares to B there. However the primitive size-2 image of w is nonzero (pair with e2 gives 1), so m_2=1. The primitive dimensions are (1,2,1), all determinant classes square, alternating anisotropic dimensions (0,1,1,0). Size 2 needs capacity 4 but has 2. Thus no symmetric extension of this partial root. The standard dot product representation exists explicitly using each hyperbolic pair of columns (1,2),(3,4) and a unit column per odd center. This control is a symmetric finite-field matrix with arbitrary marks, not a graph-shaped square at the Ramsey scale.

Exact local Python audit using prior primitive and Witt functions: 194 genuine C4-free atlas graphs, 179 irregular, 148 primitive checks, two nonzero graph marked-rank controls; 110 marked synthetic controls from even nilpotent roots, 20 nonzero marked ranks. All pass. Explicit separating matrix passes unmarked root and forced-pair equations but fails marked budget. Audit repeated byte-identically. New Lean module checks local capacity arithmetic and finite-matrix paired moments; full orthogonal Jordan extraction remains mathematical.
