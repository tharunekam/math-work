# Arbitrary weights for the fifteen-colour 273-edge, 76-arc orientations

For 72 of the 225 labelled optimal orientations, every choice of fifteen nonnegative weights has normalized accepted weight at most 5/9. All 225 satisfy the same bound when the distinguished blank block has mass at most one third. The other 153 also satisfy it when their distinguished block is heavier and its union with a heaviest ordinary block is acyclic. Each of these 153 has exactly one ordinary block meeting that order condition. These conclusions use weights summing to one. Homogeneity gives their cubic counterparts at arbitrary total mass.

The three blank components each have five vertices. Two are complete and have masses a and b. The last has mass c and exactly one anomalous directed pair within it, with endpoint masses u and v. Let rᵢ be vertex i’s full outgoing mass, xᵢ its own mass and V = Σᵢ xᵢ(rᵢ−1/3)². For every one of the 225 orientations, ordinary triples are precisely the triples with no outgoing fork and with at least one nonblank pair. The computational verifier expands the full polynomial on all 680 cubic monomials at each orientation, and the directed-pair identity on all 120 quadratic monomials. It gives

(5/9−D)/3 = V + (a−1/3)(b−1/3)(c−1/3) + uv(2/3−2c+u+v).

A reverse topological list of ten vertices with mass 2/3+q forces V ≥ (3/8)q³ when q≥0. Removing its first vertex of mass w drops a positive deficit e to max(e−w,0). The first variance term is at least w·e². If the remaining list admits coefficient A and 27A(1−C)²≥4 with C<1, its extension admits coefficient C. When w≤e this follows by expanding

27(1−C)² [w e² + A(e−w)³ − C e³] = [27A(1−C)²−4](e−w)³ + [2(e−w)−3(1−C)e]²[(e−w)+3(1−C)e].

When w≥e the term w·e² alone suffices. At length zero the deficit vanishes. The successive rational coefficients from lengths zero through ten are (100000,961,607,505,458,431,413,401,392,385,379)/1000. The last exceeds 3/8.

For c≤1/3 the union of the other two blocks is acyclic in all 225 orientations. Put t=1/3−c. Their contribution to the block product is bounded below by −t³/4. The anomalous pair contributes a nonnegative term and the order contributes at least (3/8)t³.

For c≥1/3 label the heavier ordinary block a, let δ=c−1/3 and q=1/3−b, and suppose a and c together have an acyclic ten-vertex order. Then q≥δ/2. The anomalous term is at least −8δ³/27. This follows by putting s=u+v, applying uv≤s²/4 where s≤2δ and factoring 27s²(s−2δ)+32δ³=(3s−4δ)²(3s+2δ). The variance and block-product terms together give (3/8)q³+δq(δ−q)≥19δ³/64. Their difference from this lower bound is t[(9δ−7t)²+59t²]/288 with t=q−δ/2. Thus 5/9−D≥δ³/576 throughout this sector.

## Reproduction

Use the 105 ordinary representatives in 273-76.txt and all 225 labelled optimal assignments in 273-76-all-orientations.tsv from the earlier orientation packet.

```sh
python check_anomalous_blocks.py 273-76.txt 273-76-all-orientations.tsv orders-replay.json > replay.json
cmp orders-replay.json anomalous-sink-orders.json
cmp replay.json anomalous-block-receipt.json
```

The verifier tests the stated exact cubic identities on a polynomial interpolation grid, validates the rational sink coefficients, and supplies all successful topological orders. The Lean checker request contains the recursive dependency hashes and two candidate helper modules for the universal variance and sector inequalities. Its kernel status is recorded by the pinned checker separately.
