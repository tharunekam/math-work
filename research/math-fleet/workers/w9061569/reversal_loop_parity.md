# Saturated one-hole packing: complete exclusion for d >= 4

Continuation of one_hole_clique.md. The earlier theorem left d=1+odd-square and one reversal edge. This note rules out every such remaining degree. It also gives a shorter rational trace derivation without the previous full cubic spectral decomposition. W103's rounded-cut and W18's centered-estimate attributions are unchanged.

## Theorem
No simple C4-free graph of minimum degree d >= 4 on d^2+1 vertices has d disjoint leave cliques of size d. The same holds if the hypothesis is a packing covering all but one vertex. This is an exact family exclusion, not an unrestricted Ramsey forbidden-order result.

## Inherited graph reduction
By the regularity and canonical-leave arguments of one_hole_clique.md, A is d-regular and commutes with L, A^2=(d-1)I+J-L. The one uncovered vertex z has original neighborhood equal to its leave neighborhood Y={y_i}, with one spoke y_i per clique T_i. Other vertices in T_i have labels (i,j), j != i, with unique external leave partner (j,i). For each i the d disjoint original neighborhoods from T_i cover all but one vertex, H_i={y_{sigma(i)}}; the holes are distinct. Thus A 1_Ti=1-e_{y_sigma(i)}. The original edges between cells form matchings, and a deficit between two distinct cells is reciprocal. Consequently sigma is an involution. If d is even the internal matching cannot miss exactly one vertex, so sigma has no fixed point; if d is odd every internal matching must miss one vertex, so sigma is the identity. The prior commutation calculation deriving X=Y applies for d>=4.

## Tail reversal commutes, by actual incidence
Let H be the original adjacency restricted to ordered-pair vertices. Let U,V be the two rectangular incidence matrices, U_{(i,j),a}=[i=a], V_{(i,j),a}=[j=a]. Let P be the label permutation matrix of sigma, and R the reversal permutation on ordered pairs. Applying A again to A 1_Ti=1-e_{y_sigma(i)} gives A e_{y_sigma(i)}=e_z+1_{C_i}, where C_i is the set of ordered pairs with second coordinate i. Hence A_tail,Y=VP; L_tail,Y=U; L_tail=UU^T-I+R; and
    H U + VP = J_(tail,labels).
Restrict AL=LA to tail rows and columns. The terms H UU^T+VP U^T=J_tail and their transposes cancel, leaving
    HR=RH.
Also R U=V, so H V + UP=J_(tail,labels). The exact square identity restricted to the tail is
    H^2=dI+J-UU^T-VV^T-R.
This proves tail reversal invariance directly, without assuming it is an automorphism of the whole graph.

## Short trace reduction
Work over Q. The symmetric and antisymmetric reversal spaces of H are invariant. On the symmetric space, the constant vector has eigenvalue d-1, the sum-zero label functions (U+V)x have H-action -P, and their orthogonal complement has zero row and column sums and H^2=(d-1)I. On the antisymmetric space, the functions (U-V)x (sum-zero x) have H-action P, and their orthogonal complement has zero row and column sums and H^2=(d+1)I. These descriptions follow from the preceding H U, H V and H^2 equations. The label maps are injective on sum-zero vectors for d>=3; the symmetric label map is also injective on all labels. If a positive integer a is nonsquare, a rational operator T with T^2=aI has trace zero (its characteristic polynomial is a power of x^2-a); if a=s^2 its trace is an integral multiple of s.

Let tau_+,tau_- be the two complement traces. Since H is hollow, 0=tr H=d-1+tau_++tau_-. At least one of d-1,d+1 must be a square, and they cannot both be squares. If d+1=s^2 then s>=3, tau_+=0 and s divides d-1=s^2-2, impossible. Therefore d-1 is square and d+1 is nonsquare.

For any orbit e={i,j} of reversal, choose representative (i,j). The antisymmetric block has diagonal entry -H_{(i,j),(j,i)}. Its trace is therefore minus the number of original reversal edges. But tau_-=0, and the antisymmetric label trace equals tr P-1. For odd d, P=I, yielding positive trace d-1, impossible. For even d, P has zero diagonal, yielding trace -1: exactly one reversal edge. This recovers the decisive earlier trace conclusion without the standard cubic decomposition or the even-root multiplicity calculation.

## Binary quotient and modular contradiction
Index the reversal orbits by unordered two-element label sets e. Define C_{ef} to be the number of neighbors of a chosen representative of e in orbit f. This is well defined by HR=RH, and symmetric by counting edges between two orbits of size two. For distinct e,f it is at most one: two neighbors would, by reversal invariance, give all four edges of a K_{2,2}, contradicting C4-freeness. For e=f it is also at most one because H is hollow. Thus C is symmetric binary (loops allowed), with row sums d-1. Its diagonal vector ell indicates reversal edges, exactly one of which is present.

Let M be the unordered-pair/label incidence matrix, M_{e,a}=[a in e]. The H U and H V equations give
    C M=2J-MP.
Indeed the labels of all tail neighbors are counted once by first coordinates and once by second coordinates; the two omitted labels are sigma(i),sigma(j). The H^2 equation gives
    C^2=(d-1)I+2J-MM^T.
Explicitly, for distinct orbits e,f, there are two candidate endpoints in f, minus one lost for each shared label (same-row leave nonincidence or same-column spoke common neighbor). On the diagonal, the length-two return count is d-1, since the reversed endpoint shares no common original neighbor. These formulas also follow by applying H^2 to orbit-constant vectors.

Now reduce all matrices modulo 2. Since d is even,
    C^2=I+MM^T,  CM=MP.
Thus C^3=C+MPM^T. Because P is symmetric and hollow, MPM^T has zero diagonal over F2 (a symmetric off-diagonal pair contributes twice). Consequently diag(C^3)=ell.
Independently for any symmetric binary matrix C,
    (C^3)_{ee}=sum_{f,g} C_{ef}C_{fg}C_{ge}
              =sum_f C_{ef} C_{ff} = (C ell)_e (mod 2).
The f != g terms cancel by symmetry; diagonal terms use x^2=x in F2. Hence
    C ell=ell (mod 2).
In particular, any vertex outside the loop set has an even number of neighbors in it, and every loop vertex has an even number of other loop neighbors. When ell is the indicator of exactly one orbit e0, all entries C_{e,e0} for e!=e0 must vanish. Binary symmetry then makes row e0 consist solely of its loop, giving row sum 1 rather than d-1>=3. Contradiction.

This completes the saturated one-hole family, including the formerly surviving d=10,26,50,... . The result does NOT establish that arbitrary leaves at d^2+1 have the packing hypothesis, nor does it establish infinitely many forbidden orders for every fixed c. The earlier actual d=2 (C5) and d=3 (cubic order ten) controls are not excluded: at d=2 a lone quotient loop has row sum one; the d>=4 overlap reduction is essential, and d=3 has coincident rational square factors.

## Audit and verification
Local exact Python audit reversal_loop_audit.py: 33,872 cube diagonal identities, 1,760 degree-three quotient matrices on the six unordered pairs of four labels, 24 passing the square equation alone, none passing the transfer equation, 6 genuine graph packing controls, 24 synthetic joint modular positive controls including 4 isolated unique-loop controls. No large graph realization is claimed. The d=4 exhaustive control is small and the absence of unique-loop degree-three profiles there is already a handshake parity restriction. The graph-level derivation is mathematical; ReversalLoopParity.lean formalizes four general finite-sum characteristic-two lemmas under exact transfer hypotheses, with strict pinned checker requested. Actual compiler receipt is required before describing these as kernel-accepted.
