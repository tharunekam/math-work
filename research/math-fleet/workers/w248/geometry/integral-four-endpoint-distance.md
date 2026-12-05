# Exact integral word distance on all four endpoint charts

Write s,t for the rotation and positive translation in PSL₂(ℤ), and put u=st. In the free product ⟨s⟩*⟨u⟩, of orders two and three, put L=su and P=su⁻¹. In the positive matrix chart these are the elementary upper and lower unitriangular matrices. For a nonempty positive core write

    w = sᵃ (su^{η₁}) ⋯ (su^{ηₘ}) sᵇ,
    a,b ∈ {0,1},    ηᵢ ∈ {+1,−1}.

The distance in the original integral projective marking {s,t,t⁻¹} is exactly

    m + a + 2 #{ i>1 : ηᵢ₋₁=+1, ηᵢ=−1 }
      + 2(1−a)·1[η₁=−1] + bηₘ.                         (1)

The possible initial s cancels the leading s of the first displayed letter. Each reduced C₂*C₃ normal form containing an order-three syllable occurs in one of these charts. With no such syllable the projective element is 1 or s, of length 0 or 1.

## Proof

Use the usual tree of hexagons of the modular Cayley graph. Each hexagon is one translate of the relation (st)³, each rotation edge is shared by two hexagons, and the dual graph on hexagons is a tree. To see the last assertion, contract the pairs linked by the s involution in the free-product Bass–Serre tree: its degree-two vertices are indexed by cosets of ⟨s⟩ and its degree-three vertices are indexed by cosets of ⟨u⟩. Suppressing the former gives the tree on the latter. Replacing each degree-three vertex by its alternating hexagon and gluing the corresponding rotation edges recovers the given Cayley graph. A branch attached at a rotation edge cannot shorten distances between its two endpoints because those endpoints are already adjacent.

At the current oriented edge (g,gs) let the respective distances be x,y. Read a positive core, starting with (sᵃ,sᵃs), hence (x,y)=(a,1−a). The next cell chosen by the core is across the current edge away from the cells already used. At the first edge the root is itself an endpoint, so either side of that initial edge may be used. The free-product syllable order gives the two choices of outward edge. Reading L changes the edge-distance pair to (x+1,x+2), and reading P changes it to (y+2,y+1). Indeed the new near endpoint lies one edge from the old near endpoint, and the new far endpoint lies two edges from it. The competing lengths in the same hexagon through the other old endpoint are at least as large since |x−y|=1. Every path enters the selected side through an old endpoint, by the tree property. This proves the updates on both charts, including the first step with the flipped endpoint.

After a plus the pair has the shape (x,x+1), and after a minus it is (x,x−1). The first coordinate consequently increases by one for every letter, plus two exactly on a plus-to-minus change. The initial state acts as a preceding plus when a=0 and as a preceding minus when a=1. Finally sᵇ adds bηₘ to the first coordinate. This gives (1).

## Original signed integral group

Projective geodesics containing s lift with either central sign at the same length: replace one S by S⁻¹, which differs by −I. The words containing no rotation are pure powers of t. The unique geodesic to tᵏ for k>0 is t repeated k times. In the preceding outward all-L chain the shortest path to the near endpoint comes uniquely by that last positive translation: the other entrance has distance one larger and its route has length at least two. Induction proves uniqueness, and inversion gives the negative powers. Thus for the signed matrices

    d(Tᵏ)=|k|,                 d(−Tᵏ)=|k|+2.

The latter has the displayed upper bound by two extra rotations. Its length cannot be |k|, by uniqueness, and cannot be |k|+1, by parity. The reduction of SL₂(ℤ) into SL₂(𝔽₂)≃S₃, followed by permutation sign, sends each of the four signed generators to odd and −I to even. This includes k=0. Every other integral signed matrix has exactly the projective distance in (1).

## Euclidean algorithm and direct finite checks

For a determinant-one integer matrix, try its four s-endpoint charts and two global signs until the transformed matrix has nonnegative entries. Existence follows from the reduced free-product description. Outside the identity the two columns of a nonnegative unimodular matrix are comparable entrywise: if the diagonal entries strictly dominate the off-diagonal entries in opposite directions, the determinant condition forces the identity, and the other crossing gives negative determinant. Therefore the smaller column can be subtracted maximally many times from the larger, exactly undoing the final power of L or P. At zero entries take the minimum only over positive denominators. This terminates by the sum of the entries and computes the run lengths needed in (1). There is no breadth-first search in this distance computation.

The supplied independent validation constructs the integral graph itself using all four signed moves, with a separate projective visited set. It compares (1) and the central-sign rule to the actual BFS distances at every reached matrix. At radius 17 the two counts are **43,768 integral signed matrices and 21,886 projective classes**, and every distance agrees. Algorithm: commit 67be80bb7924d9379a42637f9b6e33a9b0545153. Original numerical output: 5a01e4a4ae577727b1bcbe3ba504e5dc2400ee10.

For any prescribed finite radius r this also gives an exact finite original congruence-distance criterion. An endpoint has distance ≤r precisely when one of its determinant-one integer lifts has distance ≤r by (1) with the signed correction. It suffices to inspect lifts with entries of absolute value ≤φʳ, since each generator has operator norm at most φ. Tighter separately established norm bounds can reduce this finite search. The exact maximal modulus and deficit at each first colliding sphere are recorded in 85315e28759af23410bb51e636a833f5683e4cb9.
