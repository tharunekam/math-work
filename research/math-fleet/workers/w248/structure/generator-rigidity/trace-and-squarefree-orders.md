# Which modular generator pairs give the registered word metric?

Write R = Z/nZ, n ≥ 2, S₀ = [[0,−1],[1,0]], T₀ = [[1,1],[0,1]]. Give SL₂(R) the word metric of a pair and its two inverses. This note establishes two exact invariance statements. Neither establishes unimodality of the original growth sequence.

## A trace criterion valid at every level

If A,B ∈ SL₂(R) have tr(A)=0, tr(B)=2, and tr(AB)=1, there is P ∈ GL₂(R) with A = P S₀ P⁻¹ and B = P T₀ P⁻¹. In particular all their word spheres have the exact cardinalities in the registered statement.

Put N=B−I. The two-by-two Cayley–Hamilton identity gives A²=−I and N²=0. For traceless two-by-two matrices X,Y one has XY+YX=tr(XY)I by direct entry multiplication, in every characteristic. Apply this with X=A, Y=N and tr(AN)=1 to obtain AN+NA=I. In particular NAN=N.

Reduce modulo a prime p dividing n. The equation AN+NA=I makes N nonzero. Choose w with v=Nw nonzero over F_p. Then Nv=0 and NAv=v. The two vectors v and Av are linearly independent, since applying N to any relation between them kills v and sends Av to v. Pick w separately at each p and use the elementary Chinese remainder theorem on its two coordinates to choose a single w in R² having all the chosen reductions. For P with columns v=Nw and Av, det(P) is nonzero modulo every prime dividing n, hence a unit in R. The equations A²v=−v, Bv=v and BAv=Av+v now give AP=P S₀ and BP=P T₀. This construction never divides by two, so it includes even and nonsquarefree n.

Any matrix commuting with T₀ commutes with its difference E₁₂, forcing lower-left entry zero and equal diagonal entries. Commuting also with S₀ forces the upper-right entry zero. Thus the simultaneous GL₂-centralizer consists exactly of invertible scalar matrices. The number of ordered pairs with this trace triple is |GL₂(R)|/|R×| = |SL₂(R)|, by determinant surjectivity. The number of simultaneous SL₂(R)-conjugacy classes inside this one GL₂(R)-orbit is |R×/(R×)²|, by the determinant of a conjugator modulo the scalar centralizer.

Over finite fields the nonsingular trace-triple conjugacy theorem is classical. The special calculation here gives a constructive proof at all levels, and the metric equality follows from conjugating every letter. For background see McCullough and Wanderley, *Nielsen equivalence of generating pairs of SL(2,q)*, §8, https://doi.org/10.1017/S0017089512000675, and the references there to Macbeath.

## Rigidity from the generator orders at squarefree levels

Suppose n is squarefree. Assume A,B generate SL₂(R), A² = −I, (AB)³ = −I, and the actual group order of B is n. Then the marked generating pair is the image of (S₀,T₀) under an automorphism of SL₂(R). Thus changing the pair under these four constraints cannot produce a different sphere histogram at any squarefree level. The conclusion includes n=2 and n=3.

By CRT, the pair generates SL₂(F_p) at each p dividing n. These groups are nonabelian, also at p=2 and p=3, as is seen from the upper and lower elementary transvections. Hence neither B nor C=AB is scalar modulo p: either would make the generated subgroup abelian. Cayley–Hamilton and A²=−I give tr(A)=0. If z=tr(C), Cayley–Hamilton and C³=−I give (z²−1)C+(1−z)I=0. Since I and C are linearly independent over F_p, z=1. These trace statements therefore hold over R.

For every prime divisor p≥5, in decreasing order, the order of B mod p must be divisible by p. Here are the details. At a smaller prime q<p, the group order q(q−1)(q+1) is prime to p, because q+1=p would require q=2 and p=3. At a larger prime q already considered, the local order of B divides 2q: an element in SL₂(F_q) of order divisible by q has a nontrivial Jordan block and repeated eigenvalue 1 or −1. Indeed a matrix with distinct eigenvalues is diagonalizable over F_(q²) and its order is prime to q. Since over squarefree n the global order is the least common multiple of the local orders and p divides n, the p-part must come from B mod p. This proves the descending induction and gives tr(B) = ±2 at all such primes.

If 3 divides n, a noncentral element of SL₂(F₃) with order prime to 3 is semisimple, with eigenvalue order dividing 2 in the split case or 4 in the norm-one nonsplit case. Since its order divides squarefree n it cannot have order four. An element of order at most two is scalar in SL₂(F₃). Generation excludes this possibility, so B mod 3 is also nontrivially unipotent up to sign. At p=2, SL₂(F₂) acts faithfully as S₃ on its three nonzero vectors. A is a transposition and AB is a 3-cycle because they generate and have orders dividing 2 and 3. Their product gives B as a transposition, of trace zero. This equals 2 in F₂.

Choose the scalar unit u ∈ R× by the CRT signs, with u=1 at p=2 and tr(B)=2u at each odd prime. Then u²=1. When n is odd the negative sign would give even local order, inconsistent with the odd global order n, so u=1. In general (uA,uB) has traces 0,2,1. The preceding theorem gives a simultaneous GL₂-conjugacy of this pair to (S₀,T₀).

For even n define χ(g) ∈ Z/2 by reducing modulo 2 and taking the permutation sign on the three nonzero vectors. Both S₀ and T₀ have odd sign, and uI reduces to I, so χ(uI)=0. The map g ↦ (uI)^χ(g) g is a group homomorphism by centrality and is its own inverse. It sends (S₀,T₀) to (uS₀,uT₀). Composing this map with the simultaneous conjugacy proves the asserted marked group automorphism for even n as well.

## Scope and comparison

On SL₂(F₁₃), the independently verified pair A=S₀, B=[[6,10],[9,0]] satisfies both modular relations and generates the whole group, yet has consecutive sphere sizes 254,252,254 at radii 13,14,15. Its B has order 14. The pair with B=[[7,10],[9,0]] gives the same obstruction with B of order 7. They illustrate the significance of the order and trace restrictions. Neither pair uses the registered generator T₀. The word-metric question for (S₀,T₀) still requires an adjacent-radius comparison.
