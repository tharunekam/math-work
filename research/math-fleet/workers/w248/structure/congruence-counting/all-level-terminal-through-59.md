# Original signed terminal descent through 59

For every n≥4 the original signed terminal comparison g_(D−1)≥g_D holds when g_D≤59. The new paired populations are 56 and 58. At n≥1025 a folded component has at least 65 projective neighbors, enough for either case. The full small-level signed archive applies below that cutoff. The fixed-edge and exchanged-edge reflection classification from all-level-terminal-through-55.md supplies the connected cases and the invariant-component inventories.

For 28 projective sites the census finds 128,120 connected centered supports below the target of 56; 22,974 pass exposure and none admits both left marks at its available budget. For 29 sites there are 33,288 centered supports, 4,279 exposed and no surviving pair of left marks. For the remaining disconnected configurations the allowed number b of new projective sites is always zero or one. Put R=4+2b. Two neighborhoods are too far apart to both meet a two-step-connected image with at most b exterior sites when their components have distance greater than R.

## Two components

If the components have unequal sizes, each must be fixed by the modular reflection. For their close placements, normalize the larger integral shape A. Its possible reflections have the form hδ, with h determined by the image of one anchor. As the whole large component lifts through its closed stars, retain the integral symmetries of A. The same transformation must carry the placed small component to itself modulo n. Test each possible point equality by the two signed coordinate gcds; allowing different moduli for candidate comparisons is conservative. Only then screen the left marks. For distant components use the two-component embedding and own-neighborhood arguments of the through-55 theorem.

At K=28 there is one equal-size case, 14+14 with both closed sizes 27. No invariant 14-site support has that size and passes exposure. The two components are exchanged. At distance at least seven, if any left mark sends the first component toward the other side with even one exterior point, the reflected inverse mark sends the second toward the first with a reflected exterior point. Each such point is within distance two of its respective target neighborhood. The two neighborhoods are at least five apart, so the two points are distinct, exceeding the budget of one. Thus a cross image would have to fit *exactly* into the reflected neighborhood. None of the 14 integral translation/reflection representatives admits such an exact cross embedding. On their own sides each component already needs an exterior target beyond its 27 right sites. Those exterior targets cannot coincide by the same distance inequality. For distance three through six the near check uses the specific reflected partner of each shape.

| Projective sites | Close placements in all two-component rows | With disjoint right neighborhoods | Simultaneously allow both marks |
|---:|---:|---:|---:|
| 28 | 340,200 | 277,058 | 0 |
| 29 | 263,476 | 220,044 | 0 |

The unequal-size portion at K=28 retains only 24 disjoint placements after requiring the common reflection, and at K=29 none remains. Counts are across the checker’s rooted shape and orientation choices.

## Three components

The only possible small components are two six-site hexagons, each with 12 right neighbors. At K=28 the large component has 16 sites and right size 30 or 31. At K=29 it has 17 sites and right size 32. There is one six-site, 12-neighbor shape up to left translation and reflection, and it is reflection-invariant up to translation. Denote the large component by A.

If all three components are mutually farther apart than R, a left image of A must stay on the large side: it cannot fit into a single 12-site neighborhood with at most one exception. If only the two small components are close, enumerate their relative positions through R. An anchor and coordinate-gcd test rules out embedding A in the union of their neighborhoods even with b exceptions. If just one small component is close to A and the other is far from both, the distant small neighborhood is too small to receive the image of A. The checker tests the large sources by themselves against the two near neighborhoods and rules out a simultaneous left rotation and translation. In all these cases staying only on its own side contradicts the single-component bound for A.

In a connected configuration of close components, at least one small component B is close to A. Enumerate its relative placement a w z⁻¹ for right-word distance three through R. Every symmetry of A has already been determined. If it exchanges the two small components, the other one is represented by the exact image hδ(B) in the chart. This chooses an integral lift with the required reduction even if a different spelling of the placement would lift elsewhere. If it fixes them individually, B must be invariant modulo n. Every close B in these three rows fails that requirement. The verifier includes the more general fixed-component branch, checking all placements of the third component near A or near B if this preliminary test passes. Finally each actual surviving representative is tested against all possible conjugated left marks.

| Large sites / right size | b | Small relative positions tested | Large plus one small positions tested | Distinct disjoint reflected triples | Allow both marks |
|---|---:|---:|---:|---:|---:|
| 16 / 30 | 1 | 108 | 432 | 214 | 0 |
| 16 / 31 | 0 | 30 | 124 | 62 | 0 |
| 17 / 32 | 1 | 108 | 460 | 230 | 0 |

No tested large component fit into a close small pair, and no reflected triple even retained the left rotation. This proves the last comparison for the two new even populations. Every odd signed terminal at n≥4 has an unpaired matrix, so the established unpaired theorem through 66 supplies 57 and 59.

Run node verify-reflected-terminal-through-59.cjs to regenerate the complete case ledger, including the connected counts, partitions, congruence comparisons and three-component positions.
