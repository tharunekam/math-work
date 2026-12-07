# Three-component deletion and the exceptional two-point component

There are 36 three-component spectrum rows at projective population 34 and 41 at population 35. The verifier distinguishes triples by their pairs (site count, right-neighborhood count). Distinct pairs are individually fixed by the global reflection. Equal pairs can either be fixed or exchanged, and an exchange permits underlying shapes without any individual reflection. The calculation uses unrestricted owned shapes for the exchanged member and reflected shapes for fixed members.

For distinct components, use the existing close-pair, close-triple and isolated-target tests. In precisely three rows a single marked copy of the largest source can fit the middle component. In each row the smallest right neighborhood, even with b exterior sites, has capacity below the site counts of both larger sources. Test all placements of the smallest component within 4+2b of either larger one. None admits their common reflection.

| K | Site counts | Right counts | b | Large–small disjoint placements | Middle–small disjoint placements | Remaining K |
| ---: | :--- | :--- | ---: | ---: | ---: | ---: |
| 34 | 17,16,1 | 32,31,4 | 0 | 204 | 200 | 33 |
| 35 | 17,16,2 | 32,31,6 | 0 | 380 | 372 | 33 |
| 35 | 18,16,1 | 34,30,4 | 1 | 2,344 | 696 | 34 |

The smallest component is isolated in the proximity graph. No marked image of a larger component can meet its neighborhood: the remaining image would have to lie in that same neighborhood apart from at most b exceptions. Delete the smallest component. The larger two retain reflection, their exposed sites and their exact right neighborhoods. The sum of those two right sizes plus b is below twice their combined size, so the two-component obstruction at the displayed remaining K applies. The rank-34 two-component calculation is independent of every rank-35 calculation.

With two equal small components, the hexagon-pair test handles the 6-site, 12-neighbor case. Otherwise run the fixed triple screen when individual invariant shapes exist and the exchanged-small screen on every unrestricted small shape. Checking both conjugate translations and their quotient trace handles the remote case. Some equal pairs have no individually fixed representatives.

With two equal large components, normalize the fixed small component, enumerate every close placement of one large member and obtain its exchanged partner by reflection. If the small component has no close large neighbor, no large marked image can enter its isolated neighborhood, by the computed embedding obstruction. Removing the small component leaves right mass plus b below twice the size of the two remaining large components.

A fixed close large neighbor survives only for site counts (16,16,2), right counts (30,30,6), b=1. There are 1,294 disjoint fixed-shape large–small placements and two admit a common reflection. All connected triples of individually fixed components fail the mark test. If the second large component is remote, it has two possible shapes for each of those two placements. Each remote shape has an allowed embedding into the close pair. In all four cases its own chart has no local conjugate of T, and no two distinct cross-embeddings have the quotient trace required for the simultaneous actions of T and its inverse. This rules out the last fixed case.

Run `node verify-reflected-triples-34-35.cjs 34` and `node verify-reflected-triples-34-35.cjs 35` for the complete rows, including all placements, shape counts and exceptional deletions.
