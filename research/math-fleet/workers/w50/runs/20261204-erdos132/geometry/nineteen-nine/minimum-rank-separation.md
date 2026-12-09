# The smallest distance in the three remaining endpoint diagrams

Let D>L>0 be the two highest distances. Suppose four old endpoints A,B,V,W satisfy AV=BV=AW=D while BW≤L and VW≤L. Then

    AB>2(D−L)/√3.

To prove this, scale and rotate so A=(0,0), V=(D,0), B=(x,y), and W=(p,q). Write d²=x²+y² and Δ=D²−L². The common D-circle gives 2Dx=d², so x≥0. The other circle gives p≤D. The short BW edge therefore implies

    Δ+d²≤2xp+2yq≤d²+2yq.

The short VW edge implies p≥D−L²/(2D)>0. Hence

    4D²q²≤L²(4D²−L²).

Since Δ>0 and y²≤d², squaring Δ≤2yq gives

    D²Δ²≤d²L²(4D²−L²).

The strict comparison needed to conclude 3d²>4(D−L)² follows from the positive identity

    3D²(D+L)²−4L²(4D²−L²)
      =(D−L)²(3D²+12DL+8L²)+4L³(D−L)>0.

Every adjacent endpoint pair in the bare eleven-cycle has this three-diameter configuration. The same holds for every adjacent pair in diagram198. In path diagram194 the exceptions are {0,1} and {5,6}; every other adjacent pair has the configuration. These statements follow directly from the fixed adjacency lists, and all required short pairs are absent from those diameter lists.

For the two path exceptions use the opposite perfect-matching partners. At {0,1}, take A=0, B=1, V=5 and W=6. Then AV=BW=D and all other pairs except AB are at mostL. Ptolemy gives D²≤AB·VW+AW·BV≤AB·L+L². Hence AB≥(D²−L²)/L>2(D−L)>2(D−L)/√3. Reversing the two opposite pairs proves the same bound at {5,6}.

A two-contact outsider u with a common diameter mate V satisfies uV<2(D−L)/√3 by the height comparison in common-mate-gap.md. Such an outsider exists in all three retained sectors. Thus all the above ordinary endpoint pairs exceed a genuine distance of the complete board. The direct all-pairs argument also covers every nonadjacent pair. If two nondiameter endpoints share a diameter mate, the explicit graph witnesses provide the preceding three-diameter configuration. If they have no common mate, choose opposite partners AV=BW=D. Then AW,BV≤L and VW≤D, so Ptolemy gives AB≥(D²−L²)/D≥3(D−L)/2>2(D−L)/√3. Each diagram contains two induced disjoint diameters, which imply D²≤2L² and hence D≤2L. The executable certificate records all45 pairs for each ten-endpoint diagram and all55 pairs for the eleven-cycle. It follows that global rank1 is absent from every old pair in all three diagrams.

The old ten- and eleven-site boards have at least eight lengths. In all three diagrams they consequently have exactly the global ranks2 through9. Every distance uV from a two-contact outsider and its common mate is the single missing rank1. If two such outsiders use chord lengths s₁ and s₂, their heights satisfy kᵢ−hᵢ=t and t(kᵢ+hᵢ)=D²−L². Therefore their height sums agree, then their heights agree, and their circle equations give s₁²=s₂². Since chord lengths are positive, s₁=s₂. All their contact chords have one common old length.

The solver seed now removes rank1 from every old edge. The Ptolemy argument completes the path case beyond the earlier partial seed restriction. Its complete earlier searches retain their immutable pre-change sources. The repeated-chord consequence is recorded here for the subsequent contact-profile refinement. The argument received an independent mathematical review. Native Lean verification and the complete theorem assembly remain pending.

## Repeated contact chords

For the bare eleven-cycle let h be the old penultimate edge count. If k outsiders have two old contacts, s have one and z have zero, then k+s+z=8 and 2k+s=20−h. Hence k=12−h+z≥12−h. For diagram198, the penultimate multiplicity is at least20, giving k≥11−h. All two-contact masks in these two diagrams have common diameter mates. Two distinct outsiders cannot use the same chord, since their circle intersections must lie on the same side as its common mate and thus coincide. Consequently at least the displayed number of distinct old boundary edges share one global length.

repeated-boundary-rank.cjs enforces this necessary condition. Its finite-domain support computation was compared with all assignments for four edges over three ranks, across every nonempty domain and every minimum count from one through four. All 9604 domain/count cases agree with brute-force arc supports. For path194 at most two two-contact masks lack a common mate, so at least9−h good boundary chords are equal. The complete contact audit also guarantees at least one good chord. The rule therefore uses max(1,9−h) among the eight good path boundary edges.
