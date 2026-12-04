# A separate terminal A cut supplies a larger first host

For independently sized AB, AC, BC profiles with positive bounded gaps, the
sufficient condition for a first-host synchronous schedule relaxes to

    H = X_AB[0] >= max(X_AC).

Use the original S(0) word up to the shared final A event. At that point
the clocks are (2,2+2q,2r+3), with BC terminal, AB and AC both granting A
their turns. Instead of a shared event, take AC alone. The clocks become
(2,2q+3,2r+3): AC and BC are now both terminal, so C's finish handoff
returns the AC permission to A. AB is still at its even second clock.
Take AB alone at a distinct A leaf, with preceding physical gap H. This
reaches exactly the original (3,2q+3,2r+3). Finish the same AB suffix.

The actual A gap list is X_AC ++ [H] ++ tail(X_AB). The AC-marked leaves
are the initial through the final leaf of X_AC. The AB-marked leaves are
the initial leaf, the *next* leaf after the final AC leaf, and the later
AB suffix. Thus the first AB height is max(max(X_AC),H)=H, and all other
A heights are direct. Neither B nor C's trace has changed. This argument
includes q=0 and requires no lower bound on any Y beyond the original
positive physical gap convention.

The reader choices are also quota-local under a payoff that fixes H and
places all AC heights at most H. Above H, all AC marks occupy one child
shared with AB's first, followed by the other AB-only children. At the
height-H node the first AB leaf is in the first AB child, which contains
no further AB leaf. Its AC marks use m>=1 children. The header is
T S^(m-1) F^(n-1): the shared child aligns the first leaves, every
remaining AC child is S-only, and AB's second mark starts a fresh F-only
child. Below the unique shared child, the F quota is one and the header is
T S^(s-1) recursively at each shared location. The construction therefore
does not need to distinguish max(X_AC)=H from max(X_AC)<H at the header.

This is a proven ordinary finite scheduling/reader-layout extension, not a
claim that an actual game residual can automatically perform the finish
handoff. Its formal word uses distinct terminal events; a checked
certificate for the older equality word does not certify this variant.

## No lookahead is needed to select any A header

In fact the three clauses for A are the restriction of one unconditional
algorithm. At every shared node, without inspecting H, use
T S^(m-1) F^(n-1) and recurse with the same rule on its initial T. Above
the host, m=1; below its first shared child, n=1. Substitution gives
precisely the three local clauses just proved. H need only exist in the
mathematical verification of the resulting cut order; it is not an input,
guess, or observation of the allocator. Pair payoffs must still imply the
inequality to ensure this merged tree has the requisite single-host
chronology. The distinction matters: the very same header code makes
well-defined choices on incompatible profiles as well, where that clock
chronology may fail.
