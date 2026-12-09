# Excluding the five-cycle with a leaf at each vertex at fourteen sites

In the setting of `fourteen-eight-core.md`, diagram 200 has ten diameter endpoints. Its diameter graph is a five-cycle with one leaf at each vertex. The four other points have no diameter spoke to any endpoint and no diameter edge to each other.

The completed search `fourteen-eight-frontier-200.json` contains 8,656 visited nodes, an empty pending stack, and precisely one full endpoint rank word in lexicographic edge order:

```
145888642236787531458886236787145882367145231
```

The search imposed the cyclic endpoint order, all five opposite diameters, all eight ordered distance ranks, and the exact endpoint inequalities in `fourteen-eight-length-cones.md`. The word is invariant under rotation of the ten endpoint indices by two positions. This gives an order-five isometry of any real realization, since distances on a noncollinear triple determine an isometry uniquely. An order-five isometry cycling five distinct planar sites is a rotation. Its two site orbits therefore form concentric regular pentagons. The relative angle and radii are unrestricted except for the rank incidences.

The certificate uses the complete word directly. Its projective system of coplanar Gram minors has successive nonzero dimensions 14 and 18, so the finite-spectrum test on the endpoints alone is insufficient. Append one of the four other sites. Every spoke from it to the ten endpoints uses one of the seven nondiameter ranks. The exact projective slice verifier `fourteen-eight-moving-endpoints.cjs` branches over all seven possibilities for each marked spoke and checks all Gram rows. At three spokes it has examined all 343 assignments. Only 28 four-spoke and 14 five-spoke prefixes remain. Every surviving branch has a finite algebraic spectrum by the end of the fifth spoke. There are 145 recorded spectra and zero generic profiles.

For each irreducible spectrum, `fourteen-eight-endpoint-fields.cjs` reduces an exact planar frame at a nonsingular split prime. Every outside site is calibrated by its radii to three noncollinear marks and retains nonzero distance from each mark. Two distinct outsiders have a nonzero old distance between them. The reduced points consequently retain distinct coordinates in any hypothetical four-site extension. Enumerating the seven nondiameter spoke classes gives a finite candidate graph, with one edge whenever the two reduced points have a nondiameter old distance. None of the 145 spectra admits a four-clique. See `fourteen-eight-field-words/145888642236787531458886236787145882367145231-slices.json` for the degrees, irreducible factors, specialization primes, eligible site counts and clique decisions.

Therefore diagram 200 cannot occur as the diameter graph of the fourteen-site eight-distance subset.
