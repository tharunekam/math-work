# Replacing an arbitrary word code by a well-founded tree

This file describes the intended proof, not a checker receipt. It concerns
a new lower layer in the negative construction; it makes no assertion at
the unresolved exponent beta=omega^3.

Every countable well-order of type greater than one has a monotone map
to the natural numbers with each fiber of strictly smaller order type.
If the order has a maximum, take the initial segment below that maximum
as one piece and the singleton maximum as another. Otherwise enumerate
the carrier, not necessarily in increasing order, as e(0),e(1),... .
The key of x is the *first* i with x ≤ e(i). This key is monotone. Its
i-th fiber is contained below some point larger than e(i), so its order
type is strictly smaller. The empty and singleton orders are terminal.

Transfinite induction on order type then assembles a natural-branching
well-founded tree whose leaf order is the given order. A leaf really
supplies a finite list of child numbers. There is no assumption that all
these lists have the same length. This distinction matters: unrestricted
finite variable-length words can have infinitely descending prefix
subtrees and do not have the same guaranteed extraction property.

The proposed rank step works on any subset, taking the first child as a
monotone natural key. If its order type is at least omega^(k+1), either a
single child still has that order type (skip one actual physical label)
or arbitrarily high children have fiber order type at least omega^k
(mark one physical label on request). Finite prefix and countable tail
bounds rule out the alternative. Recursion on the actual subtree makes
every run finite, even when a skip consumes no quota. If this construction
is fully joined to the outer layers, it would cover candidate negative
cores gamma=delta+3 for positive delta, not gamma=3 itself.

The dependent-sigma carrier and path declarations are in W19PrefixTree;
W19NaturalSplitter, W19PrefixAssembly and W19PrefixRepresentation
implement the representation. Consult their receipts and the latest
worker index before treating any proposed endpoint as established.
