# The exact proper two-level interface

Let X be a nonempty positive gap word using at most two distinct values, and
let Y be the constant word of length `len(X)-1` with value h, where
`0 < h ≤ min(X)`. Then the uniform three-pair profile has a schedule in which
AC becomes terminal only when AB is already terminal. In particular no
early finish by C is needed.

This is an arbitrary-length consequence of the already reconstructed U(p)
family in `../frontier/NESTING.md`; it is not a conclusion from enumeration.

Let p be the last position of the maximum M of X. All gaps after p are
strictly smaller than M. Because X has at most two distinct values, that
suffix is constant at the smaller value, or empty. Consequently

`max X[p+1:] ≤ X[-1]`.

The maximum property gives

`max X[:-1] ≤ X[p]`,

and the lower-height assumption gives

`max Y[p:] ≤ h ≤ X[0]`.

These are exactly U(p)'s three inequalities. Its construction starts AC at
A's p-th AB cut, nests the initial AC segment inside AB gap p, and nests the
remaining AB suffix inside AC's final gap. A's two final cuts are shared.
When p is the last X position, the entire AC copy lies inside that final AB
gap and again A's two final cuts are shared. BC then finishes its remaining
suffix with AB and AC already terminal.

Thus the stronger prefix invariant holds for the constructed event word:

> At every prefix, if AC has reached its terminal clock, AB has reached its
> terminal clock too.

This proves the desired completion interface for all lengths and all positive
two-level choices, not merely X over `{1,2}` and h=1. The executable
`proper_two_level.py` directly calls the U(p) constructor and reconstructs
both the profiles and this prefix invariant for three representative long
words; no target search is involved.

## Limits relevant to composition

This interface cannot be extended to arbitrary three-valued X: the checked
uniform example `X=(2,3,3,2,1), Y≡1` requires an early-C finish in the finite
synchronous model. It is not enough to know that each lower component is
individually realizable. A composition must align the actual cut positions
and preserve the prescribed maxima across component boundaries.

Equal counts of maximal X gaps do not force a bijection between the top
components of A's two decorations. One AB maximum-height interval can host
several AC maximum-height intervals, as the S(0) family demonstrates. What
is available is monotone overlap and interval-maximum compatibility.
Likewise, B's flat Y span crosses no physical gap above h, but an assertion
that it lies in a particular BC block requires endpoint coverage by that
BC decoration. Unstarted and exhausted tails must be handled explicitly.

The next unresolved step is a composition that respects those interfaces and
the repeated X-word cursors for three-valued X. Neither the proper two-level
theorem nor the two-valued-X theorem in `FLAT_NESTING.md` supplies that step.
