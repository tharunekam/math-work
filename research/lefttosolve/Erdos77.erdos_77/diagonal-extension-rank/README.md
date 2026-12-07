# A one-vertex test for matrix rank at a diagonal Ramsey threshold

Let k≥3. Let G be a graph of order R(k,k)−1 with neither a k-clique nor an independent k-set. Let F be any field and let M be any matrix over F indexed by its vertices whose off-diagonal entries are 1 on edges and 0 on nonedges. Permit arbitrary diagonal entries.

**Theorem.** The ordinary matrix rank is at least k−2. If (k−2)·1_F≠0, it is at least k−1. Thus the latter bound holds in characteristic zero at every k≥3 and in characteristic two at every odd k≥3.

Adjoin a vertex joined exactly to Z={v:M_vv=0}. The extended graph has order R(k,k). Every monochromatic k-set must use the new vertex. A red one gives an old red clique C of order k−1 inside Z. Its principal matrix is J−I, where J has every entry equal to 1. A blue one gives an old independent I of order k−1 disjoint from Z. Its principal matrix is diagonal with every diagonal entry nonzero, so M has rank at least k−1.

On m=k−1 coordinates, (J−I)x=0 implies x_i=Σx_j for all i. Its kernel therefore consists of the constant vectors c·1 with (m−1)c=0. The nullity is at most one, and is zero if (k−2)·1_F≠0. A principal restriction cannot increase rank. This proves both assertions.

## Equality forces a binary set-intersection representation

Suppose M has rank exactly k−2. The preceding argument forces positive characteristic p dividing k−2, and supplies a zero-diagonal red clique C of size m=k−1. Write A=J−I on C. Then A has rank k−2, the same as M. Consequently M's columns indexed by C span its whole column space: even their restrictions to C have the full rank. Their sum is zero: its restriction to C is zero since A·1=0, and restriction of the column space to C is injective because its dimension equals the rank of A. Every trace t_v=(M_sv)_(s∈C) thus has Σ_s t_v(s)=0, using symmetry of M. Its entries all belong to {0,1}, including those of vertices in C.

Since A t=−t on the hyperplane Σt=0, the column of M at v agrees on C with −Σ_s t_v(s) M[:,s]. Both are in the column space, so they agree everywhere. In particular,

    M_uv = −Σ_{s∈C} M_us M_sv,
    M_vv = −Σ_{s∈C} M_sv² = −Σ_{s∈C} M_sv = 0.

Thus all diagonal entries vanish. The graph is represented by subsets T_v⊆C of size divisible by p. For distinct vertices, the intersection size |T_u∩T_v| is 0 modulo p on nonedges and −1 modulo p on edges. Repeated traces are allowed. They form independent twin classes of size at most k−1.

In characteristic two the representation is alternating and the published Godsil–Royle symplectic coloring gives N≤(k−1)(2^((k−2)/2)+1) in the possible even-k equality case. At the first larger order the lopsided local lemma for red/blue complete-subgraph events verifies additional even parameters. The independent finite tests are kept as separate evidence.

The argument concerns finite graphs at the exact Ramsey threshold. The registered Erdős 77 question asks for the limiting value of the kth roots of the diagonal Ramsey numbers and remains open. The incidence proof of critical one-vertex patterns was previously checked on W16 in ExtensionPatterns.lean. The universal conditioning argument, fixed finite extension and ordinary matrix rank are the contents of this packet. Work on the finite size of arbitrary noncritical low-rank graphs remains independently relevant.

## Finite characteristic-two equality cutoff

For even k, an equality fit of rank k−2 over a field of characteristic two has zero diagonal and entries in its prime binary subfield. Rank over the extension field equals rank over the prime field (the same nonzero minor criterion). Godsil and Royle's symplectic graph coloring theorem (https://doi.org/10.1006/jctb.2000.2003) bounds its chromatic number by 2^((k−2)/2)+1, so its vertices number at most (k−1)(2^((k−2)/2)+1). Let n be one more than that ceiling. The lopsided local lemma from the separate binary order paper gives R(k,k)>n as soon as e[K C(n−2,k−2)+1]≤2^K, K=C(k,2). The accompanying exact integer checker verifies this comparison for every even 194≤k≤514 and verifies that the same sufficient test fails at 192.

For k≥514, put h=k−2. Then C(n−2,h)≤[e(n−2)/h]^h≤e^(h+2)·2^(h²/2), since (1+1/h)^h≤e and (1+2^(−h/2))^h≤e. The sufficient-test left side divided by 2^K is thus at most e³K[e/(2sqrt(2))]^h<21K(97/100)^h. The integer checker verifies this is below one at k=514. The ratio for k+1 to k is (97/100)(k+1)/(k−1)<1 thereafter. Thus rank is at least k−1 at every even k≥194 as well as at every odd k≥3. The same threshold statements hold in all fields of characteristic two.
