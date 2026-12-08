# When a nonmedian mixed bank must be the calibrated five-colour bank

In the setting and notation of ORDINARY-COMPONENTS-AND-WEIGHTED-TAGS.md, let M count all raw edges whose two digit groups are marked triangles or rhombi, and let F count all raw edges whose two groups are both unmarked. Assume the bank contains at least one pair of marked groups. For a nonmedian norm, the three different projections at a marked triangle imply the following exhaustive lower bounds on the palette size of any second coarse coset.

* If it contains a pair of marked groups, it uses all five tags. The first coset already uses five.
* If it contains an edge incident to a marked group, but no marked pair, it uses at least three tags. All incidences in that coset come from the W−M raw edges outside marked pairs.
* If no edge in it meets a marked group, its whole mass is at most F.

Thus F<L and either W<8L or (W<10L and W−M<3L) force the entire bank into one coarse coset. In the first alternative, any second coset containing a marked incidence uses three or more additional colours, contradicting capacity. In the second, it cannot contain two marked endpoints because that would need ten colours; it cannot contain just one because the three hues would require at least 3L. Both alternatives exclude the entirely unmarked coset by F<L.

Now suppose a marked T,R edge occurs. Such an edge needs at least five true colours. If the single-tag or weighted crowded-tag test fails, there cannot be six in this bank. Hence there are exactly five provided the bank is nonmedian relative to the chosen global frame. The five-colour classification makes the bank the uniquely calibrated one: the ordinary T,R charts require a median residue direction. This conclusion remains valid even when the raw bank mass could pay for six or more colours. The component and multiplicity tests for the calibrated chart then apply at that larger raw mass as well.

The case distinction is evaluated for both possible global orientations in dense-calibrated-shape-grade.mjs. The restriction to one coarse coset is a count of raw edges and uses no positional assumptions on the unmarked digits.
