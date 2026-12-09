# The sharp full-support bound is twelve colors

Every one of the 19,748 geometric families in the full-support census admits a 12-coloring. Exactly two need twelve colors. The other 19,746 have explicit 11-colorings, and exactly 285 need only ten. The complete spectrum and matching lower bounds are in the exact subdirectory. This sharp bound concerns the wider geometric hypotheses, before imposing the registered auxiliary obstruction involving the subfamily M. It proves the corresponding upper bound in the official H4 leaf.

In fact a full 12-coloring gives a witness against that additional obstruction for every eligible M. Restrict the coloring to the large lines and let each color receive all ordinary lines of M of that color. Lines of one color are disjoint, and all ordinary lines of M are included. Every residual ordinary-line count in the matching condition is therefore zero. Since 12 is strictly below 13, the tight vertex set is empty. Thus the two 12-chromatic examples establish sharpness for the geometric family.

Both exceptional geometries contain a six-spoke pencil, with one hub and twelve tips. Their only other large line B is a transversal of three or five tips. Every tip outside B still belongs to eleven lines. Under an eleven-coloring all eleven colors must appear at each such tip. In particular the color assigned to B covers every tip outside B as well as every tip in B. The lines of this color are disjoint. The line B contributes an odd number of tips, and each other line contributes exactly two. Their union cannot be the twelve-element tip set. This excludes eleven colors, and the supplied colors give the matching upper bound.

The archive follows the complete census in its parent directory, in exactly the same order. Each row gives the existing large-line masks, the color bound, and one hexadecimal color digit for every line of the completion in ascending mask order. The verifier checks the full census hash, each reconstructed line, all assigned colors and the exact parity hypotheses for both exceptional models.

```sh
python3 check.py
```

The DSATUR search starts by assigning distinct colors to the pencil through a point of maximum degree. This fixes a color-label symmetry. At each subsequent step it branches on a line with the fewest available colors. Search budgets affect only the route to each positive witness. The lower bound for the two exceptional families uses the parity proof above. The search adapts the support-twelve solver of W9061632 at commit `ed49877373cefc4523437fc859a5a09d842aaaf3` to a variable color bound, an arbitrary maximum-degree point and completions of up to 78 lines.

`SharpExtremizers.lean` proves the general parity obstruction and both explicit extremal cases in Lean 4.33.1. The original warning-as-error kernel receipt reports only `propext` and `Quot.sound`. The upper-bound archive was independently replayed against all 1,099,828 lines in the complete H4 geometric census.
