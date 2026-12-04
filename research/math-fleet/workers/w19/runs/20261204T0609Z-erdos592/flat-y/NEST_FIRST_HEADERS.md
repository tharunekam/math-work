# First-host reader headers from current quotas

Consider the conditional S(0) construction in the positive-child tree
script. All six profiles may be nonconstant and all lengths may differ.
Assume both copies of each paired endpoint share a physical nested tree.
Suppose the winning payoffs fixed, before A opens its root, the finite
value H = first AB gap = maximum AC gap. Both X words are nonempty. The
following prescriptions for the reader tags of marked children use only
H, the current node's depth, its role inherited from its parent, and the
actual two local quotas exposed when this header opens.

A's first view F reads AB and its second view S reads AC. The first F
leaf is the first S leaf and the second F leaf is the last S leaf.
The common ancestor of all S leaves is at height H: no S gap exceeds H,
and at least one has height H. It is also the common ancestor of F's
first two leaves. In any ancestor strictly above H there is exactly one
S-marked child and the first two F leaves belong to the first F-marked
child. Numbering only marked children, that header is T F^(n−1) for the
local F quota n. Recur into T with the same role, descending by one level.

At the height-H node both current quotas n (F) and m (S) are at least
two. The first F child has only one F leaf: another would precede the
second F leaf without crossing height H. Likewise, S's first and last
marked children are distinct. Set this header to

    T S^(m−2) T F^(n−2).

In the first shared child, the sole F leaf and the first S leaf coincide.
Its descendants use T S^(s−1) for the current S quota s; the F quota is
necessarily one at every shared node below this first T. In the second
shared child, the last S leaf coincides with the first F leaf. Every
shared descendant of an endpoint glue uses S^(s−1) T F^(f−1) for current
quotas s,f, and recursively uses that same endpoint rule on T. At leaf
headers T simply means both readers mark the same physical leaf. Every
exclusive child retains the indicated view's complete marked subtree.
The formulas apply unchanged when H=1, when either local quota is two,
or when either endpoint glue has a unary view.

B reads its initial BC-first profile (S), then its AB-second profile
(F), sharing exactly the last S and first F leaf. C similarly reads
BC-second (S), then AC-second (F), sharing those endpoints. Both local
plans are S^(s−1) T F^(f−1), recursively at every shared node. Positive
subtree quotas and consecutiveness of child leaf intervals prove this
by induction. The potential empty second *gap* profile has exactly one
marked leaf, so no empty reader skeleton must be allocated here.

The argument specifies a role and a complete reader word before any index
of its current header is played. Choosing H is a separate predicate on
already-winning outcomes; this note does not obtain it for arbitrary
payoffs. Reader tags count marked children, not physical arities or
unmarked filler. Numeric header allocation, advancement through mandatory
and plain residuals, preservation of prior endpoint histories, and the
terminal C-to-AB handoff are distinct actual-game obligations. This is
therefore a causally compatible conditional reader plan, not an H3
playback theorem or the ordinal partition relation.
