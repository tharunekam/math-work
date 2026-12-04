# Moment obstruction and a periodic extension for the four-bridge cap

A direct cap with the original four-bridge core cannot be tiled entirely by scaled, shifted, or reversed copies of the basic integer triple and the standard odd quartet. This impossibility holds at every width and every permitted translation. The four-edge integer tile from Q supplies the shortest same-midpoint correction with a different moment. Three small, acyclic sets of such tiles satisfy the necessary moments for the active search cases. These are partial constructions.

## Global moments from the prescribed slots

Write O and I for the still-free high outgoing and incoming offsets after subtracting the fixed core and the high sink. The remaining high–high arcs are a bijection O→I. Their unweighted moments are prescribed regardless of connectivity or neutrality. Define D_j = sum over I of u^j minus sum over O of u^j, for j=1,2. Their edgewise contributions are b−a and b²−a²=(a+b)(b−a) for an arc a→b. In particular, at any common doubled midpoint S, the second-moment contribution is S times the first.

In the raw Q frontier at C≥26 there are C−8 outgoing and C−9 incoming holes. Their first moment difference is 13−C and their second difference is −C²+26C+363. To verify these expressions, at C=26 directly sum the two frontier sets to obtain counts 18 and 17, first difference −13, and second difference 363. Passing from C to C+1 translates every old hole by one, and introduces one zero in each hole set, since the Q tails and heads separately run through every residue modulo eight and every corresponding endpoint offset is less than C+1. Thus the count difference is −1, the first difference changes by −1, and the second changes by twice the old first difference minus one. These recurrences give the stated formulas.

For a core translated by s, let x and y be the sums of its outgoing high offsets minus its incoming high offsets at s=0, first powers and second powers respectively. Both directions have the same number of high endpoints, so translation preserves x and takes y to y+2sx. A negative coordinate in the raw eight-HH catalog represents a high offset before translation; the four low endpoints are tagged separately. Removing one outgoing high sink z then gives

```
D1 = 13 − C + x + z
D2 = −C² + 26C + 363 + y + 2sx + z².
```

A basic neutral triple at integer midpoint p has signed half-spans k(2,−3,−6) for nonzero signed scale k. Its first moment is −14k and its second is −28pk. Each standard odd neutral quartet with signed spans k(−3,5,9,45) has first moment 56k, and hence also contributes zero modulo seven to both moments at any admissible doubled midpoint. Thus any union of these two tile families must have D1=D2=0 modulo seven.

At direct z=s+10, write δ=C−s. If D1 vanishes modulo seven, then δ≡x+23. Substitution into D2 cancels the s coefficient and gives

```
D2 ≡ y − x² − 20x + 532    (mod 7).
```

| Fixed core | x | y | Forced D2 modulo 7 when D1 vanishes |
|---|---:|---:|---:|
| Original | 33 | 661 | 4 |
| 0 | 47 | 717 | 4 |
| 1 | 47 | 1165 | 4 |
| 2 | 119 | 2381 | 1 |
| 3 | 85 | 1701 | 0 |
| 4 | 75 | 1501 | 4 |
| 5 | −29 | −579 | 0 |

Hence the all-width contradiction applies to the original core and cores 0,1,2,4. It allows any number of standard odd quartets and any number of basic triples. For the original core, the simplification D1=56+s−C forces C≡s whenever all those displacements vanish. D2 then becomes 112s+1124 modulo seven, or 4, proving the contradiction immediately. The zero entries for cores 3 and 5 only mean that this particular obstruction vanishes.

There is a further restriction independent of a chosen collection of tiles. At any doubled midpoint put λ_S=sum(b−a) over its selected residual arcs, reduced modulo seven. Then sum λ_S=D1 and sum Sλ_S=D2 modulo seven. If D1=0 and D2 is nonzero, at least two **different residue classes of S modulo seven** must have nonzero aggregate displacements. Contributions at a single S class would cancel in both moments. In particular at C=70,s=0,z=10 with the original core, even an arbitrary single odd neutral quartet remaining beyond only basic triples is impossible. Its first moment would have to vanish and hence its second would vanish as well.

## Short integer tiles

For a neutral row at an integer midpoint, retain at most one of k or −k for each unsigned half-span. Using both would make an isolated two-cycle. At |k|≤11 let e_d∈{−1,0,1} be its signed coefficient for unsigned d. The relation is sum e_d/d=0. The unique maximal prime powers 7,8,9,11 remove those four terms. At 5 the two terms 5 and 10 satisfy 2e₅+e₁₀=0 modulo 5, forcing both to vanish. Of the remaining denominators 1,2,3,4,6, only 4 has maximal power of two, so it vanishes. Clearing denominators now gives 6e₁+3e₂+2e₃+e₆=0. If e₁=0 the only nonempty row up to reversal is (2,−3,−6). If e₁≠0 the other three coefficients must have the opposite sign, giving (1,−2,−3,−6).

Thus Q's own four-edge subpacket, represented by signed half-spans (1,−2,−3,−6) up to orientation, is the other neutral relation in this range. It has high offset span 12. Its first-moment displacement is −20, nonzero modulo seven. Half-spans bounded by 5 admit no nontrivial row, since both of the listed possibilities require 6. The four-edge tile provides a shortest-span same-midpoint remedy.

## Counts and explicit partial constructions

Fix one odd neutral quartet with first moment d_Q at doubled midpoint S_Q. Cover every other residual edge using n3 basic triples and n4 of the four-edge integer Q tiles. For the original core there are C−18 residual edges before the quartet. Therefore

```
3 n3 + 4 n4 = C − 22.
```

For an eight-HH core the right side is C−23. Let each four-edge tile at pᵢ use signed scale aᵢ. Its arcs are pᵢ−j aᵢ → pᵢ+j aᵢ for j=1,−2,−3,−6. The necessary moment congruences are

```
−20 sum(aᵢ)   ≡ D1 − d_Q       (mod 14)
−40 sum(pᵢaᵢ) ≡ D2 − S_Q d_Q   (mod 28).
```

These statements include translates, reversals and arbitrary integral scales. They impose no short-row bound on the basic triples.

For the previously saved C70/C90/C150 original-core seeds with s=0,z=10, S_Q=47, d_Q=−56, and the neutral basic triple at p=21, these count and moment conditions give the following lower bounds. Each listed group of choices was checked for free incoming and outgoing slots and absence of a physical cycle alongside that existing seed. The counterexample to basic-triple-only tilings does not invalidate the larger unrestricted cap models.

| Width | D1 | D2 | Minimum n4 | Explicit extra Q-tile choices (pᵢ,aᵢ) |
|---:|---:|---:|---:|---|
| 70 | −14 | −1956 | 3, divisible by 3 | (37,+1), (56,+1), (35,−2) |
| 90 | −34 | −4636 | 2, congruent to 2 mod 3 | (35,−1), (52,+2) |
| 150 | −94 | −17476 | 2, congruent to 2 mod 3 | (30,+1), (50,+3) |

At width 70 the signed scales sum to zero modulo seven and the signed first moment of their centers sums to two modulo seven. All three illustrated width cases attain their minimum number of four-edge rows at the **partial-seed** level. The seeds do not establish that the untreated slots admit a triple cover. The control script `tile_moments.py` and its receipt `tile-moments.json` give the explicit edges, prove all moment calculations, and exhaust the small-denominator signed relations.

## Padding a complete seed by one Q packet

For completeness there is a precise width-8 recurrence. For width C the frozen inward graph has edges (C+8j−a,C+8j−b) for (a,b) in the eight-edge Q packet and j≥0. Write P_C for the j=0 packet. The frozen graph at C is exactly the disjoint union of P_C and the frozen graph at C+8. Thus if E is a complete neutral cap at C, E∪P_C is a complete neutral cap at C+8, with the same numerical sink offset and the same low bridges. The directed graph before choosing a frontier cut is literally unchanged. No new isolated cycle can be introduced. The eight added arcs have sixteen distinct raw endpoints in this Q packet; the corresponding finite length increases by eight.

The physical interpretation can also be checked without an infinite graph: the case with width C+8 and m fixed has the same n as width C with m+1; its added cap packet is exactly the last absolute Q copy of the latter. The split port labeling therefore changes by one strand spin. In the existing notation U_new = D₁ ∘ U_old ∘ A₋₁. The 30-map admissible family is invariant under this spin, as every one of its maps covers all six spins and spin changes commute. The same remains true for the projected six physical wirings.

Conversely, when E at C contains all of P_(C−8), subtracting that packet peels the cap to width C−8, provided the smaller width is in the valid domain. For a search that fixes a particular high–high core as part of the cap, apply this symmetry reduction only if peeling leaves that prescribed core present. For the original core C>s+53 suffices to make P_(C−8) disjoint from it. Calling a large-width search complete after forbidding peelable caps would also require coverage of the corresponding smaller-width cases. This recurrence transports a complete seed; it supplies no seed on its own.
