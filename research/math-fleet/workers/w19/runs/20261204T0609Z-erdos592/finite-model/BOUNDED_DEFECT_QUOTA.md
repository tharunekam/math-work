# A quota bound beyond constant right cut heights

**Lemma.** A nonempty sequence of marked leaves in tree preorder has no adjacent LCA above height h if and only if all its leaves lie in one level-h subtree. Let D be the number of marked immediate children of that node, with every marked child mandatory and every unmarked child cut-free. Then

    number of marked leaves = D + number of adjacent gaps of height strictly below h.

There is no requirement that the positive child sizes agree. If the sizes are c_1,...,c_D, each child contributes c_i−1 internal gaps, every one below h. There is one height-h transition between each consecutive pair of occupied children. No gap straddles nonconsecutive children because their leaf sets are convex in preorder. Summing the internal gaps gives the identity. The one-leaf case gives D=1 and no gaps. A tree with no cut has no distinguished occupied level-h node in this assertion.

**Causal consequence.** Suppose a live inside pair already promises max(Y)≤h and, for the right projection, at most B(D) adjacent sub-h gaps, where B is a fixed function or the bound is otherwise known when D is disclosed. The right quota D is exposed after the unary ancestors leading to that node but before its marked child indices are allocated. At that point the right cut count N satisfies D≤N≤D+B(D), so its entire Y gap word and its paired X gap word are both finite-valued observations. The full inside cut balance gives |X|=N and |Y|=N−1. Encode each word as a tagged length plus a padded function into the finite height alphabet. The two-residual prediction theorem can therefore fix these completed words and subsequently permit any compatible level-h reader plan.

This is strictly more general than flat Y (B=0). For example at h=2, two marked blocks with 1 and 3 marked leaves have D=2 and two smaller gaps. Neither the count nor the individual distribution of the defects must be fixed before the branching quota. Finiteness is used only *after* the disclosed D. A family with unbounded sub-h gaps even for one fixed D is not covered. A finite prediction at one residual also cannot create a missing global bound.

**Limit.** With B>0 there can be more than one mark in a selected child; the child-level interleaving is not determined just by the level-h reader word. Matching nested projections, current turn permissions, and earlier numeric/header commitments is still necessary. No new flat- or nonflat-Ramsey result is claimed here.
