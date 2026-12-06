# Field multiplication normalizer excludes order 27 without an order-nine search

Conditional on the regular ternary translation geometry (2187,3,27). This is an algebraic strengthening of LINEAR-FIXED-PLANE-BOUND.md (2d8c8111546d15932c6cffbca63e734b362c9f4d), the dimension-three quotient-kernel exclusion in README.md, and RANK-TWO-QUOTIENT-NORMAL-FORMS.md. In particular it does not need the separate computational order-nine exclusion mentioned in README.md. It is not a proof of the unrestricted registered theorem.

**Theorem.** If the linear automorphism group G contains an elementary abelian subgroup K of order nine, then G=K. Consequently the linear automorphism group of any such geometry has order dividing nine. This excludes the abelian exponent-nine order-27 possibility independently of any order-nine cap enumeration.

## Proof

Every nonidentity order-three element fixes exactly one three-dimensional vector host. By the common-fixed-line exclusion (../elementary-nine/COMMON-FIXED-LINE.md), K has a common pointwise fixed host H. The pointwise stabilizer of H in G has order at most nine by the kernel argument of LINEAR-FIXED-PLANE-BOUND.md (or that argument restricted to the setwise stabilizer of H), and hence equals K.

Use the notation Q=V/H and W=intersection of ker B_w for the induced quotient operators B_w=g_w-I. The previous classification has dim W=2 or 3; the latter is excluded by the exact cap computation in README.md. In the rank-two case, the field normal form identifies K,W and T=Q/W with F9, and identifies a two-space J of H with F9. The maps B_w:T→W are multiplication by w and the maps from W into H obtained by applying g_w-I to its lifts into V are u↦wu in J. This uses only these blocks, not the values of beta or gamma.

For x in the normalizer N_G(K), H is invariant because it is the common fixed space of K; W is invariant by its intrinsic common-kernel definition. Let E be the preimage of W in V. The two-space J=sum_{g in K}(g-I)E is likewise invariant. Write L for conjugation by x on K (using the additive F9 coordinates), M for the induced action of x on W, and R for its restriction to J. All three are invertible F3-linear maps. For any w,u, lift u to e∈E. Then

    x(g_w-I)e = (g_{L(w)}-I)xe,

which in J coordinates is the identity R(wu)=L(w)M(u). This identity is intrinsic: the choice of lift e is immaterial because K fixes H pointwise.

Taking u=1 and w=1 gives L(w)=R(w)/M(1), M(u)=R(u)/L(1), and R(1)=L(1)M(1)≠0. Consequently F(z)=R(z)/R(1) is additive, multiplicative and unital; it is a field automorphism of F9, hence either the identity or Frobenius. Thus R belongs to the semilinear multiplicative group of order 8*2=16. Since G is a 3-group, the order of R is a power of three. It follows that R is the identity. (In fact L and M are also the identity, since they are now scalar multiplications of order dividing eight.)

The restriction of x to H is in the local cyclic group of order three. Its nonidentity members are cyclic permutations of the three independent defect-basis vectors, and have fixed-vector dimension one in characteristic three. But x fixes the two-space J pointwise. Therefore x fixes H pointwise, and is in K. Conversely K normalizes itself, giving N_G(K)=K.

A proper subgroup K of a finite 3-group cannot be self-normalizing. For a direct proof, act by left multiplication of K on the cosets G/K. The fixed cosets are precisely N_G(K)/K. All other orbits have size divisible by three, and the total number of cosets is divisible by three when K is proper. The number of fixed cosets is then divisible by three and at least one, hence at least three. This contradicts self-normalization. Therefore G=K.

Finally if |G|=27, its action on the 109 hosts has a fixed host because 109≡1 mod 3. The kernel of restriction to it has order at least nine by the local C3 bound and at most nine by the earlier fixed-plane theorem. It is elementary abelian, so the theorem just proved excludes |G|=27. Together with the existing bound |G| divides 27, the improved bound is |G| divides nine.

## Independent finite replay of the multiplication step

The exact JS verifier verify-multiplication-normalizer.mjs at c5532da714c9d5800418698e23ece96eea6ea6c3 (Git blob 54ebc9e0e03eb8e190d09fed57ac736fc2574ab1, read back with byte-for-byte text equality) uses F9=F3[i], i²=-1. It enumerates all 48 invertible F3-linear maps, tries every pair L,M, constructs R(z)=L(z)M(1), and checks all 81 identities for each pair. It verifies that there are exactly 128 triples, with sixteen possibilities for each component, and exactly one triple all of whose components have 3-power order (the identity triple). It independently checks multiplicativity of normalized R for every retained triple. The executed JS assertions passed with summary linear_maps=48, triples=128, distinct_R=distinct_L=distinct_M=16, power3_triples=1.

This is a conditional mathematical theorem with an independently executed exact finite check of its field step. No new Lean-kernel verdict, unrestricted existence conclusion, or upstream submission is claimed. No construction reservation changes.
