# An unmarked heavy atom requires spare marked coordinates

Use the generic clipped positive stationary K=8 model and its marked predecessor signatures from HEAVY_ATOM_CODES.md. Let u be an unmarked B atom above one half. Select any one of the marked B atoms s above one half. Choose marked A owners so that a_u sends to u and a_s sends to s. Row capacity makes a_u and a_s distinct. Both receive every other marked B atom heavier than one half, since neither can send to a second atom of this size. On their alternating square with u and s, either A middle costs us>1/4. Any selected B middle costs at least min(u,s) to the pair Hessian. The weight it can distinguish comes from s and the outside coordinates among the marked B atoms of mass at most one half. If q is the number of those outside coordinates and W their total mass, then

    8 min(u,s) ≤ 3(s+W),    W ≤ q/2.

For m≥2 marked B atoms above one half, pick the smaller of any two; its mass s≤3/4 since HEAVY_ATOM_CODES.md permits at most one B atom above 3/4. Hence W>4/3−s≥7/12, giving q≥2. In particular exactly three B marks allow at most two arbitrary atoms above one half: there are already at most two marked and at most one unmarked, and the sole possible combination of three would require q≥2 rather than q=1. This corollary needs no numerical mass cutoff or real-box search.

If an unmarked u and just one marked heavy s do occur on a three-mark side, the two remaining marks have total mass >4/3−s. The same weighted inequality applies to each selected marked heavy, independently of the number of marks on either side.

For exactly one marked heavy s≤5/6 and two remaining marks c,d, the chosen owners must disagree on both outside bits. If they agreed on either, their total distinguishing mass would be at most s+1/2≤4/3, against 8 min(u,s)>4. Thus every marked owner of u has the complementary two-bit outside word to every marked owner of s. In particular each owner group has a single outside word.
