# Thirteen marks determine a 43-point board on 97 sites

A free board has no four equally spaced occupied sites. Its coordinates run from 0 to 96. Among all free 43-point boards, exactly one contains the following 13 sites.

```
0, 1, 2, 4, 5, 45, 50, 51, 91, 92, 94, 95, 96
```

Its mask is 146767558337685062349257554103, with the low bit at site 0. The companion Width96.md gives an independent proof that 43 is extremal. The numerical value is in Fausto A. C. Cariboni's table credited by OEIS A003003. The present result identifies a set of required occupied sites that uniquely determines this particular extremizer.

## The finite proof

Each seven-site wing already has five specified marks. A free seven-site board cannot have six marks: any one omitted site would have to meet all four consecutive progressions and so equal the middle site, which misses the step-two progression. The two wings therefore have masks 55 and 118. In the seven central sites 45 through 51, the mask has to contain 97. Checking all 128 possibilities against every physical progression among the prescribed marks and the chosen centre leaves exactly 97, 99, 101, 103, 105, 107, 109, 113, and 115.

For each centre, split the board into two 45-site outer parts and the seven central sites. An outer part together with the centre occupies a 52-site interval. Its two parity lanes have 26 sites each. The generator fixes the selected wing and centre in the lanes and enumerates every free lane of each required population. Every even-step progression is internal to one lane. For each odd step, the two marks of the progression in one lane exclude the rows that contain both other marks in the opposite lane. Intersecting these conditions enumerates the free 52-site halves.

For each possible division of the required outer population, the join places both halves in physical coordinates. Every remaining progression meets both outer parts. If its central requirements are present, the marks it requires on the left exclude every right row containing its other marks. The program groups these clauses by their required left mask. It traverses a binary trie of left words, applies a clause as soon as all its required bits appear in the intersection at a node, and carries the surviving right rows to both descendants. Every crossing clause requires a nonempty left mask, so clauses already present at the root are applied on entry. The program also tests every surviving full board directly against its physical progressions. To exchange unequal populations it reverses the centre and physical coordinates. Larger-half populations beyond 24 are directly exhausted by the final per-centre replay for all sizes 25 through the theoretical maximum, allowing five required marks in the other wing.

Across the nine centres the join covered 53,887,922,211 candidate pairs, visited 769,256 trie nodes and applied 1,202,843 clause groups. Only centre 97 and outer populations 20 and 20 returned a board. This unscreened fibre contains 9,642,914,796 balanced pairs and 17,083,039,682 pairs across all splits. Optional prefiltering of a half against the other prescribed wing only rejects a literal progression already present.

## Twelve marks determine the reflection pair

Removing site 50 leaves the reflection-invariant set
`0, 1, 2, 4, 5, 45, 51, 91, 92, 94, 95, 96`.
Exactly two free 43-point boards contain it. Their masks are `146767558337685062349257554103` and `146767289754265717648067508407`, which are reflections about site 48.

The central mask now contains 65. The physical four-term progressions on the fixed wings and seven central sites leave 20 centre masks. Reflection partitions them into twelve orbits. The preceding thirteen-mark calculation enumerated nine literal centres. They and their reflections cover every orbit except those represented by 65, 69, 73, and 77. Running the same complete parity enumeration and cross-progression join on these four gives zero boards across respectively 55,977,628,182, 34,264,476,788, 16,072,808,763, and 8,222,535,305 candidate pairs. The independent large-half check covers every possible outer population above 24 for all 20 centres.

The two masks agree on 32 occupied sites and on 43 empty sites. Among single additional required sites, precisely 21, 25, 36, 41, 44, 50, 54, 69, 70, 72, 78 select the first orientation, and their reflected positions select the second. Thus any one of these eleven sites may replace site 50 in the thirteen-mark certificate.

## Window consequences for every board of size 43

An independent search places each of the 3,453 complete 90-site 40-point masks within the 97-site interval and adds three outside marks. All 966,840 tests failed the direct physical progression check. The same test found no completion in 1,470 cases from the 14 complete 91-site 41-point masks or 280 cases from the 14 complete 93-site 42-point masks. Consequently every 43-point board has at most 39 on each 90-site window, 40 on each 91-site window, and 41 on each 93-site window.

These restrictions reduce the possible oriented pairs of seven-site wings from 1,476 to 500. There are 260 reflection orbits, including 20 fixed pairs. Each wing has four or five marks. The cap tests use the earlier 92, 94, 95, and 96 upper bounds as well. The defining-set proof above does not require the window restrictions.

## Replay

Run `node verify-fixed-wings97.cjs` from this directory. An optional list of decimal centre masks replays the selected disjoint sectors. The window tests read the original `catalogue40.json` and `six-ends93.json`, and the defining-set computation regenerates its half families from literal site coordinates. `FixedWings97.json` holds the expected per-sector counts and all surviving masks.

[OEIS A003003](https://oeis.org/A003003)
