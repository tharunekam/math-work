# Binary-field rank profiles on the parity-Krylov quotient (G23)

This is a direct necessary condition for actual C4-free graphs, including the even-degree H2 bands in W103's checked reduction at c2916d664b34002e22fd87e2d4ecc9f7f6acee67. It is not the universal forbidden-order theorem. Preserve W103's rounded-cut attribution. The earlier G21 real Krylov reconstruction used forced images and trace; the new argument is a characteristic-two alternating-form quotient and a rank-drop obstruction. No novelty relative to all external literature is claimed.

## 1. The general quotient, including mixed original degree parity

All matrices and vectors in this section are reduced modulo 2. Let A be any hollow symmetric adjacency matrix, P=A^2, and g=A1, the original degree parity vector. For a C4-free graph P is determined by the leave L and the original degrees: over the integers P=diag(degree-1)+J-L. Define, using only the proposed P,g,

    W=span{P^j 1, P^j g : j>=0},  V=W^perp,  R=W intersect V,
    Q=V/R.

Finite iteration of P gives W; no adjacency root is needed to compute Q. For an actual root, A preserves W since it sends the two generators at level j to P^j g and P^(j+1)1. By symmetry A preserves V, hence also R. The ordinary dot product induces a nondegenerate symmetric form on Q, because the radical of its restriction to V is V intersect V^perp=R.

For v in V, v^T v=0 since 1 lies in W. More generally, for each j>=0,

    v^T A^(2j) v = (A^j v)^T (A^j v) = v^T A^j 1 = 0,
    v^T A^(2j+1) v = (A^j v)^T A (A^j v) = 0.

The second equality in the first line uses x^2=x in F2 and the last equality uses A^j1 in W. The odd case uses hollowness and symmetry. Thus the descended form b(v,Abar^m w) is alternating for every m>=0. The radical quotient is symplectic, and Abar is self-adjoint for b. All polynomial combinations of these forms are alternating, including after extending the field (their matrices are symmetric with zero diagonal). In particular, over any extension field of F2 the rank of (Abar-mu I)^j is even for every scalar mu and every j>=0. Indeed the rank equals the rank of its bilinear-form matrix, since b is nondegenerate, and an alternating form has even rank: split off a nondegenerate two-dimensional hyperbolic pair whenever an offdiagonal pairing is nonzero, and induct on dimension.

This construction is necessary for arbitrary degree distributions. One must NOT apply the all-even full-space criterion to mixed degree parity without the quotient. The actual four-vertex paw graph (edges 03,12,13,23) has full-space ranks of (P+I)^j equal to 4,2,0,0, but Q=0; the quotient test correctly accepts it.

## 2. Irreducible rank-profile theorem

Let f in F2[x] be any monic irreducible polynomial of degree e>=1. Write Pbar for the induced operator on Q, and set

    r_j=rank(f(Pbar)^j),    b_j=r_(j-1)-r_j (j>=1).

Every graph realization satisfies

    b_j >= b_(j+1) >= 0,
    b_j = 0 mod 2e,
    b_j=b_(j+1) implies b_j = 0 mod 4e.

Proof: pass to a finite splitting field of f. Its e distinct roots lambda are conjugate. For each choose mu with mu^2=lambda. Since Pbar=Abar^2,

    Pbar-lambda I = (Abar-mu I)^2.

Let a_i be consecutive rank drops of powers of Abar-mu I on the whole quotient over the splitting field. They are even by section 1, and nonincreasing: applying the operator gives a surjection from im(T^(i-1))/im(T^i) onto im(T^i)/im(T^(i+1)). For j>=1 the observed drop of powers of Pbar-lambda I is a_(2j-1)+a_(2j). Only its lambda-primary space contributes. On that space f(Pbar) is (Pbar-lambda I) times an invertible commuting operator. Its ranks therefore have the same drops there. The other primary spaces contribute zero, and the conjugate roots give equal drops. Hence b_j=e*(a_(2j-1)+a_(2j)).

If two successive pair sums of a nonincreasing sequence agree, all four terms are equal. Because they are even, their pair sum is divisible by four. This proves the three conditions.

They are also sufficient for *abstract even rank-drop sequence feasibility* (NOT for existence of a square root or graph). Divide b_j by e to obtain an even integer h_j. Split it into the balanced even pair (2 floor((h_j+2)/4),2 floor(h_j/4)). The second term of the j-th pair is at least the first term of the next precisely when h_j>h_(j+1), or h_j=h_(j+1) is divisible by four. Thus concatenating the balanced pairs gives a nonincreasing even sequence realizing every observed drop. This is an exact characterization of this numerical relaxation, not just one necessary plateau inequality.

The rank can be computed on Q without choosing quotient coordinates: for a basis matrix C of V and a basis matrix D of R, rank(f(Pbar)^j)=rank([f(P)^j C | D])-dim R.

## 3. All-even degree specialization, arbitrary even H2 degrees

If all original degrees are even, W=span(1). For f(0)=1, the ranks' successive drops on Q equal those on the full space: P1=0 and by symmetry every nonzero primary eigenspace lies in V and meets R trivially, hence maps isomorphically to the corresponding quotient primary space. In particular compute ranks of (P+I)^j directly, without constructing Q. Two consecutive equal drops of residue 2 modulo 4 are impossible. A rank profile N,N-2,N-4,... with two successive drops of two is already a certificate, no high powers or real eigenvalues are needed.

This applies at all orders in the exact W103 H2 band (k+c+1)^2<=N<(k+c+3)^2 for even k. For regular k, the input P+I modulo 2 is J+L. It is a direct prescribed-leave test at the actual H2 scale, not an argument restricted to near-projective-plane completions.

## 4. Strict separation from rectangular Gram and unconstrained binary square-root tests

Start with the k*b by k*b binary affine incidence matrix B on pairs (x,y),(s,t) in {0,...,k-1} x F_b (b prime), with entry 1 iff y+t=x*s. Index in lexicographic order from zero. Make a switch (i,j,a,d) by replacing ones at (i,a),(j,d) by ones at (i,d),(j,a); the other two entries must initially be zero. The audit verifies after EACH switch that both row and column pair codegrees are at most one.

Every final B has all row and column sums k. Its integer Gram P=B^T B defines a regular prescribed leave with degree N-1-k(k-1), PSD, and a square integer determinant. For every integer weight w, Bw is an actual integer vector with norm square w^T P w and coordinate sum k sum(w). This gives the rounded incidence/cut inequalities (W103) and the signed integer norm/sum relaxations. It is NOT a symmetric adjacency realization. The new order-44 case (k=4,b=11) uses switches

    (14,32,20,27), (33,27,14,34), (1,23,43,25),
    (29,13,43,22), (18,41,40,31), (36,14,39,27),
    (28,5,31,28), (26,6,7,38), (29,40,17,32),
    (25,14,23,33), (10,40,1,4).

The determinant of B modulo the prime 65521 is 17329, certifying nonsingularity and positive definiteness of P over R. But the GF(2) rank sequence of (P+I)^j is 44,42,40,38,36,34,34. It lies in the c=0 and c=1 H2 bands. The plateau at two rules out every hollow symmetric adjacency realization. Five additional explicit certificates include the previous G21 order-28 moment example (not a fresh graph construction), and new orders 52,66,78,102, covering offsets 0 through 3. For the latter four, the audit does not certify nonsingularity. No assertion that all previous finer moment tests pass is made.

There is a further exact separation: every even-order, symmetric hollow binary-field P with P1=0 admits an unconstrained square root over F2. Indeed all powers P^j have zero diagonal for j>=1, by the same even/odd power argument as section 1. For any nonzero scalar lambda in a splitting field, the powers M=(I+lambda^(-1)P)^j have constant diagonal one and M1=1. M+J=M(I+J) is alternating, and I+J is invertible since the order is even (J^2=0). Thus every power of P-lambda I has even rank; at lambda=0 this also holds. All primary rank drops and hence the counts of Jordan blocks of each exact size are even for every eigenvalue. Equivalently every rational elementary divisor has even multiplicity. The rational canonical decomposition is therefore similar over F2 to diag(C,C), which has square root [[0,C],[I,0]]. The Gram candidates have exactly these properties, so the new necessary condition separates them even from the existence of an arbitrary (not necessarily symmetric or hollow) F2 square root, not merely from real PSD or characteristic-polynomial multiplicity tests.

A mixed-degree negative control takes the direct sum of the order-44 B and the adjacency matrix of K2. It has 44 degree-four columns and two degree-one columns, a positive-definite Gram, and quotient ranks 42,40,38,36,34,32,32. This shows the general quotient can also reject mixed-parity prescribed leaves; this particular example has low minimum degree and is not claimed to be a Ramsey-scale irregular witness.

## 5. Exact audit and scope

The Python audit uses only exact integer or finite-field arithmetic, tests the 194 nonempty C4-free graph-atlas controls, four characteristic-two affine regular controls, and cycles of lengths 5 through 24. It tests five irreducibles (x, x+1, x^2+x+1, x^3+x+1, x^3+x^2+1), exact quotient invariance and root-square rank profiles, plus balanced splits. It passed on 218 actual graphs (179 irregular, 160 mixed parity, 50 all-even), 1090 polynomial profiles, 164 nontrivial profiles, 7 positive admissible plateaus, 2362 power-square checks and 20301 balanced split checks. The full-space naive test falsely rejects 27 actual mixed/odd parity controls, all accepted by the quotient. All six specified negative regular Gram candidates and the mixed negative candidate are rejected by the new test. Repeat output was byte-identical.

The full graph-level theorem above is mathematical. BinaryRankProfile.lean formalizes four exact arithmetic statements and the finite-field hollow-square identity; strict checker receipt must be independently read. This does not yet prove a universal missing order for unbounded k for any c, nor eliminate the remaining mixed-degree graphs or quantify the growing-excess completion geometry. It supplies a new efficiently checkable modular obstruction at actual H2 orders.
