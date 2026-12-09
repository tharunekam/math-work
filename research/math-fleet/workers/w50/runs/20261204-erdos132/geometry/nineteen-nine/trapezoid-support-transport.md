# Certified support filtering for equal-product families

TrapezoidSupport.lean implements the finite support relation used by trapezoid-products.cjs. Each nonempty subset of rank labels supplies the reversed pairing from TrapezoidPartners. A subset is viable when every active edge pair has a compatible choice inside its current domains.

The support filter unions endpoint colours over all viable subsets and all incidences of an active edge. This matches the production rule when the same global edge appears in several pairs. Every physically realized equal-product family supplies one shared viable subset. The witness theorem preserves that subset through every pair. The remaining theorems establish domain containment, preservation of the actual assignment and contradiction when no viable subset remains.

The finite comparison enumerated all4096 three-rank domain quadruples for two disjoint pairs. A direct enumeration of the19 equal-product assignments for values1,2,4 gave exactly the same supported colours in every context. It covered4864 physical assignment memberships and2105 empty-table rejections.

The four exported Lean theorems have complete source proofs and await native checking. The physical common-product premise is supplied by TrapezoidProduct.product for active equal-side, equal-diameter quadruples. The serialized DomainTrace certificate and the remaining search-rule transports are still in progress.
