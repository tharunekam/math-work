# A rank bound on the remaining relative triangle rows

Let X be an integral-acyclic three-dimensional original, fix any apex, and successively remove off-apex top tetrahedra along globally free triangles until none is available. Let h be the number of residual off-apex tetrahedra. For **any number of vertices**, h≤11 suffices for a same-vertex integral completion. On **nine vertices**, h≤12 suffices.

In the exact relative chains of deletion modulo link, let Q be the signed top boundary of the h tetrahedra, E the next boundary. Then im Q=ker E integrally and Q is injective. Its h columns remain independent modulo two by exactness of this acyclic pair over that field. Restore all possible physical triangle rows for a counting argument. For a triangle r let d_r be the number of the h physical tetrahedra incident to r. Put b=#{r:d_r=1} and S=Σ_(d_r≥2)(d_r−2). All b singleton rows have been blocked by apex caps, because an unblocked one would permit another free removal. Let c be the number of additional blocked rows that were shared by at least two tetrahedra. Thus the actual number of nonzero rows of Q is

`2t = 4h − b − S − 2c.`

For nonempty H the mod-two sum of its physical boundaries is nonzero by binary independence. As the boundary of a chain, this sum is a binary 2-cycle. Any such nonempty 2-cycle has at least four triangles: the three edges of any one triangle each need another triangle and those three are distinct. The cycle's support counts all odd valences, so b+S≥4. It follows that t≤2h−2.

Every coordinate outside these t rows vanishes on every element of ker E; its E-column is a coloop and belongs to no nonzero circuit. Restricting E to the t active columns therefore leaves kernel rank h and gives rational rank t−h≤h−2. Every matroid component in the active restriction has rank at most h−2, and the omitted coloops present no obstruction. At h≤11 W01's genuine relative rank-or-corank-nine theorem applies. It yields an integral column basis in E and hence a physical unit minor in Q by complementary coordinates. Lifting the previously removed free rows proves the same-vertex conclusion.

More generally, if any active component escapes this rank test then t≥h+10. Consequently **b+2c+S≤2h−20**, in particular the effective number b+c of physically blocked nonzero rows is at most 2h−20. Caps meeting only zero rows do not affect the matrix. This bound replaces any dependence of the small residual test on the original number of caps.

At h=12 an unresolved component could therefore have at most four effectively blocked rows. For a connected H on the eight nonapex points this lies strictly inside the already verified (12,6) signed-minor test at `c9be3c4853a7f976dab01f06546132090cbbf8e8`: all 101 candidate types, 2,226 unit and 215 rank-deficient choices, zero primitive-without-unit. If H is disconnected, each connected block has size at least three, since at most one triangle is shared by any two distinct tetrahedra and Q has full column rank on each disjoint block. Thus every block has at most nine tetrahedra and the componentwise W01 corank theorem suffices. This proves the h≤12 assertion on nine vertices for arbitrary cap counts.

## Consequences for the original

All nine-vertex originals in dimension three with **at most 24 tetrahedra** extend. At sizes ≤24 with no closed core, the aggregate five-step peeling estimate gives some apex with h≤floor((5·24−15)/9)=11. The nonpeelable cases through 24 are covered by the exact apex certificates in `check_nonpeelable.py`. In fact every fully peelable nine-vertex original through 26 tetrahedra now extends by the same estimate and the h≤12 bound. The (9,5) original is independently settled for all numbers of top faces in ../nine-vertex-codim-four/PROOF.md.

At the next sizes, failure of the relative rank test when h=13 requires at most six effective caps and h=14 at most eight. These are the precise finite cases targeted by the subsequent physical row computations. The unrestricted original remains open.
