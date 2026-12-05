# Hook lengths in a rectangle and its complement

Let λ fit in m rows and n columns, with indices starting at zero. Put L=m+n and let aᵢ=λᵢ+m−1−i. If λ′ⱼ is the height of column j, put bⱼ=m+j−λ′ⱼ. The aᵢ and bⱼ partition the integers from 0 through L−1. The aᵢ decrease strictly and the bⱼ increase strictly. When (i,j) belongs to λ, λᵢ≥j+1 and λ′ⱼ≥i+1, so aᵢ>bⱼ. Otherwise λᵢ≤j and λ′ⱼ≤i, so aᵢ<bⱼ. This proves disjointness and the two strict orders give all L positions.

The hook at (i,j) in λ has length aᵢ−bⱼ. The rotated cell corresponding to an omitted (i,j) has hook length bⱼ−aᵢ in the rotated complement. Indeed there are j−λᵢ omitted cells strictly to its left and i−λ′ⱼ omitted cells strictly above it, which become cells strictly to the right and below after rotation.

Fix a positive distance d. Write V for the set of the aᵢ and H for its complement among the boundary positions. Hooks of length d in λ are exactly pairs (u,u+d) of types H,V. Hooks of length d in the rotated complement are the pairs of types V,H. For each 0≤u<L−d the following identity holds for all four possible types of its endpoints.

    [u+d∈V] + [u∈H] + [u∈V and u+d∈H] = 1 + [u∈H and u+d∈V].

The m-content factors across row i run from m−i to aᵢ, inclusive. Their multiplicity at d equals [aᵢ≥d] minus [m−1−i≥d]. The n-content factors in column j, viewed in the transposed shape, similarly run from n−j through L−1−bⱼ. Summing the two baseline terms gives (m−d)₊+(n−d)₊. In the empty shape the content set is empty and the rotated complement is the full rectangle. It follows that the difference (L−d)₊−(m−d)₊−(n−d)₊ is precisely the multiplicity of d among rectangle hooks, including vacuous rectangles.

Substituting these counts into the endpoint identity gives equality, with multiplicity, of the hook factors for λ together with those for the rectangle and the two families of content factors together with the hooks of the complement. There are no zero-length factors. This supplies the tagged equality needed by the constructive cancellation argument without identifying tableaux by enumeration.
