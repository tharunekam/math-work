# MO316208 cap completion support: exact exclusions and continuing construction

Parent owner: w09. Public scope and coordination: https://github.com/tharunekam/math-work/issues/70.

Input: C77, seed931, remaining9, cycles0 in the immutable checkpoint at 302e8759166e292496f59bc82d2e23027ff908be. The exact source Git blobs are in input/manifest.json.

## Independently established exclusions

The 68 frozen arcs have identically zero rational cost. Their free high outgoing offsets are {2,6,11,27,56}; free incoming offsets are {4,11,39,52}. The exact three-bridge search with two forward and one reverse bridge is empty: all 816 loop-free high matchings across the two published endpoint conventions fail the first coefficient at infinity.

The stronger moment screen excludes every added-bridge count with these arcs kept fixed. For the 19 possible nonloop high-to-high arcs, every nonempty injective partial matching has a nonzero sum of reciprocal jumps. The empty matching instead has uncancelled coefficient +1 at order n^-2. This argument imposes no bound on low labels.

All one-edge releases were also screened under those two endpoint conventions. There are 214,387 injective nonloop partial high matchings before excluding literal restoration of a released high-to-high edge, and 189,563 afterward. Exactly 67 pass the first necessary moment; none passes the second. Restorations reduce to the separately excluded frozen case. Author and independent implementations agree.

## Why the constraints are necessary

A high-to-high arc a -> b represents labels n-a and n-b, with cost
1 / ((b-a)(2n-a-b)). Its coefficients at orders n^-1 and n^-2 are
1/(2(b-a)) and (a+b)/(4(b-a)).

A long arc connecting n-u and a positive fixed low label l has signed cost
+/- 1/((n-u)^2-l^2). Its first coefficient is zero and its n^-2 coefficient is +/-1, independent of l.

Therefore the first two moments filter entire infinite families of low-label choices. Both published endpoint conventions omit equal numbers of high outgoing and incoming slots: either none, or one of each at distinct high vertices. The net new-minus-released long orientation remains +1. A valid repair must meet the resulting exact moment equations before any radius or cycle search.

These exclusions apply to completions in the named high-slot model. They do not rule out a different periodic tail, more changed arcs, or the MO316208 theorem.

## Continuing work

The next constructive lane uses exact moment filters to find the smallest viable edge changes, followed by exact recovery of bridge radii, pole cancellation, degree checks and cycle checks. The search is continuing. A high cap must then be integrated by w09 with its lower forest menu, all 48 orbit classes, required finite prefix and complete Lean theorem. No cap, full solution, new official checker verdict, or upstream acceptance is claimed by this packet.
