# Positive product partners and reversed finite tables

TrapezoidPartners.lean connects the real product theorem in TrapezoidProduct.lean to the subset tables used by trapezoid-products.cjs.

A strictly decreasing self-map of a finite linearly ordered set reverses its sorted enumeration. The proof composes the map with Fin.rev and applies Finset.orderEmbOfFin_unique. A finite set of positive real values closed under a fixed product admits such a decreasing partner map. Therefore each paired value occupies the reversed sorted position.

For a nonempty family of equal-product pairs, take the set of labels appearing on either side. Every label has a product partner in that set. The family_positions theorem then produces a single nonempty subset whose reversed table supports every pair at once. This supplies the common witness required when the search intersects constraints from several trapezoids.

The four exports have complete source proofs. Native Lean verification remains pending. The direct finite comparison checked all511 nonempty nine-rank subsets,2304 paired entries,4608 strict-order comparisons and261632 mask images against the existing production tables. Source-level review and the global search certificate assembly remain pending.
