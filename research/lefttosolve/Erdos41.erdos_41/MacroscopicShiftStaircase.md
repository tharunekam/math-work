# The sharp staircase for shifts longer than a color interval

Use the hypotheses and notation of MacroscopicSharedShifts.md. Three disjoint finite color classes Qᵢ lie in an integer B₃ set A, nᵢ=|Qᵢ|, m=max nᵢ, N=Σnᵢ, and D is the largest diameter of an individual class. Let t be outside A−A, with |t|>D. B(t) counts the shared-vertex translations of colored triple sums. Put

    h = floor(D/(|t|−D)).

Then

    B(t) ≤ m floor(Nh/(3h+1)) ≤ (3h/(3h+1)) m².

For |t|>2D this gives B(t)=0. The first three nonzero constants are 3/4 for 3D/2<|t|≤2D, 6/7 for 4D/3<|t|≤3D/2, and 9/10 for 5D/4<|t|≤4D/3. Every step is asymptotically sharp throughout its interval of shift-to-diameter ratios.

## Every connected component of pair records is a small tree

Take t>0 by reversing orientation. Use one node for each pair record from MacroscopicSharedShifts.md. A record has two positive vertices and two negative vertices. Each vertex occurs positively in at most one record, and negatively in at most one, as follows by subtracting the record equations at a common endpoint and applying B₃. Each record has four distinct vertices because t is outside A−A. For every vertex belonging to two records, connect their nodes by an edge. Parallel edges are retained.

Consider a connected component with k≥1 nodes and e edges. It has precisely 2k−e positive-only vertices and 2k−e negative-only vertices. In each color the positive-only and negative-only vertex counts agree, because each individual record uses the same colors on its two sides, and deleting an internal occurrence deletes one of each sign in that color. Summing the k record equations cancels the internal vertices. The contribution from each color is bounded by its diameter times its number of positive-only vertices. Thus

    kt ≤ (2k−e)D.

If D=0, no record can exist. Otherwise t>D implies e<k. Connectedness requires e≥k−1, so e=k−1 and the component is a tree. The flux inequality becomes k(t−D)≤D, hence k≤h. This argument also rules out parallel edges and cycles.

The component uses 4k−e=3k+1 distinct vertices. Different components use disjoint vertex sets. Since k≤h one has k/(3k+1)≤h/(3h+1). Summing over components bounds the number r of records by floor(Nh/(3h+1)). Each record extends in at most m ways by a common vertex of the third color. This gives the stated upper bound.

## Sharp examples on each step

Fix positive integers a,b with 1<a/b≤2 and take h=floor(b/(a−b)). Each gadget has h intended pair records. Choose core vertices p₀,…,pₕ in one color, and separate auxiliary vertices qⱼ⁻,qⱼ⁺ for 1≤j≤h in a second color. Take M copies for each of the three ordered core–auxiliary color assignments (1,2), (2,3), (3,1). Then every color has m=(3h+1)M vertices.

Choose distinct formal basis symbols U₀,…,Uₕ,V₁,…,Vₕ privately in every gadget. Number all resulting symbols from zero to F−1, where F=3M(2h+1), and replace symbol i by Kⁱ for some integer K≥16. Set H=Kᶠ and t=aH. For each gadget take the following positive integers:

    pⱼ = H + j(a−b)H + Uⱼ,
    qⱼ⁻ = H + Vⱼ,
    qⱼ⁺ = H + bH + Uⱼ₋₁ + Vⱼ − Uⱼ.

Thus pⱼ+qⱼ⁺−pⱼ₋₁−qⱼ⁻=t for each j. All low parts have magnitude at most 3H/K. The high parts in every color vary between H and (1+b)H, since h(a−b)≤b and each color includes auxiliary vertices. Consequently D/H→b as K→∞.

Here is a direct check of B₃ and the exact number of shifts. Write the j-th intended signed record as a vector gⱼ on all vertex symbols, with coefficient +1 at pⱼ,qⱼ⁺ and −1 at pⱼ₋₁,qⱼ⁻. Whenever a relation between at most two three-term sums has zero lower coordinates, its vector of vertex multiplicity differences is an integer combination Σcⱼgⱼ. In detail, the coefficient at qⱼ⁺ fixes cⱼ. The private Vⱼ coefficient fixes the coefficient at qⱼ⁻ to −cⱼ. The remaining Uⱼ coefficients then fix those at the p vertices by consecutive differences of the c's. Distinct gadgets do not share lower coordinates. Successive reduction modulo K recovers all lower-coordinate equalities from the ordinary integer equality, since in a difference of triples each lower coefficient has absolute value at most six. This is equally valid when the integer equation includes t on the right.

In one gadget the sum of the absolute vertex coefficients of Σcⱼgⱼ is exactly

    2 Σⱼ|cⱼ| + |c₁| + Σⱼ₌₁ʰ⁻¹ |cⱼ−cⱼ₊₁| + |cₕ|.

The last three terms are the total variation of the coefficient sequence with zero endpoints. A nonzero signed vector with Σcⱼ=0 across all gadgets has both a positive and a negative integer coefficient. Its total variation across the padded sequences is at least four, and 2Σ|cⱼ|≥4. Thus its absolute vertex-coefficient sum is at least eight. An equality of two three-term sums has absolute coefficient sum at most six and requires Σcⱼ=0 by the high-coordinate equality, so the multisets must agree. All vertices are distinct because their private-coordinate vectors are distinct. This proves B₃ for the ordinary integer construction.

When the right side is t, the high-coordinate equality requires Σcⱼ=1. The sum of absolute vertex coefficients is then at least four, ruling out a single-vertex difference equal to t. If Σ|cⱼ| exceeds one it is at least three by parity. The total variation is at least two, so the absolute vertex-coefficient sum would then be at least eight. Thus every difference between two pair sums or two triple sums equal to t uses exactly one coefficient cⱼ=1. For a pair-sum difference this is the j-th intended record. For a triple-sum difference there is an additional common vertex. Distinct lifts by a third-color vertex give distinct colored translates. Hence precisely 3Mh records contribute and

    B(t)/m² = 3Mh/m = 3h/(3h+1).

For a rational target ratio take M,K→∞. The actual D/H approaches b. At an upper endpoint a/b=1+1/h, the exhibited h-record component itself forces D/(t−D)≥h once t>D, while convergence gives D/(t−D)<h+1 for large K. Interior target ratios have the same eventual step by convergence. An irrational target ratio is obtained by rational approximation inside the same step. The constructions establish the finite extremal constants for macroscopic shifts. Their diameters can grow much faster than m³.

The companion verify_macroscopic_staircase.mjs enumerates integer examples on seven steps, with interior-ratio and boundary-ratio cases. The largest case checks 73,150 unordered triples with repetition and finds exactly 600 colored translates, all shared, on step h=8.
