# Sharp nine-point reduction by deleting the second rare colour

Write 0, 1 and 2 for the three ordinary colours, which must each occur on at least ten of the 36 edges. Write 3 and 4 for the two exceptional colours. Both exceptional colours occur and together use at most six edges. The graph deletion lemma supplies either (a) seven old sites without colour 4, with an isolated vertex for colour 3, or (b) two three-edge matchings.

In (a), the four-colour seven-site lemma restricts the old sites to IDs 5471 through 5506. Exactly 67 pairs of a model and a colour satisfy the necessary count and isolated-vertex conditions. The recorded site and colour automorphism of model 5493 exchanges marks 3 and 1. All subsequent estimates therefore use 66 marked models.

For each external vertex, delete every old site joined to it by colour 4. Its remaining incident edges and all old edges form a four-colour diagram, giving a short list of possible spoke vectors on that labelled anchor. A nonnegative vector of three integer weights forces one of the two external vertices to contribute at least the recorded threshold to the three ordinary counts. The threshold is checked as the ceiling of the old weighted deficit, after subtracting the largest possible contribution from the mutual edge and dividing by two. At the high external vertex there are at most three colour-4 spokes. This bound is checked for each weight using the available ordinary edges and the total exceptional-colour budget.

| Stage | Masks | Four-colour spoke possibilities | Surviving frequency tests | Physical exclusions |
|---|---:|---:|---:|---|
| Heavier exterior spoke | 1,130 | 27,165 | 545 | 442 five-site algebraic, eight six-site algebraic and 66 two-circle. Exactly 29 remain. |
| Partners of those 29 | 715 | 8,855 | 395 partners and 415 final-colour words | All 415 fail. There are 315 two-circle, 75 five-site, 17 four-site and eight six-site obstructions. |
| Two-matchings first spoke | 204 | 1,613 | 736 | 180 five-site, 25 six-site and 111 two-circle obstructions leave 420 vectors. |

In (b), each exterior vertex has one colour-4 spoke into the old six. Deleting that endpoint leaves a five-site anchor and a four-colour six-site diagram. There are 1,928 balanced candidate triangles on the 420 surviving vectors after enforcing the colour multiplicities and matching conditions. A list of 354 impossible pairs meets every such triangle. These use 221 five-site, 14 six-site, eight four-site and 111 two-circle obstructions. Each archived balanced triangle identifies the selected pair that rules it out.

`data.json` contains the complete reduction. Each labelled algebraic obstruction gives an existing proved catalogue ID, an injective map of its sites and an injective map of all four colours. A circle obstruction identifies two distinct centres and three distinct common sites with the two colour labels. The verifier checks every displayed edge equality. Run `node verify.mjs models.tsv amalgamation.json weights.json data.json`. The complete argument still requires stock Lean integration of the graph partition and these numerical tables.
