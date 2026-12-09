# Kernel transport for the completed eleven-cycle search

The ordinary exclusion is recorded at a32ac4e262fade261e10f742aea12cab86cbeadf. It covers all 1816 penultimate masks through 109 dihedral representatives and 24724 search nodes. All search frontiers and complete rank-word lists are empty.

## Eight-color encoding

The geometric separation argument removes global rank 1 from every old endpoint pair. The eleven endpoints use at least eight distances, so their old palette consists exactly of global ranks 2 through 9. Encode global rank r as color r-2.

The existing finite/ReflectedGramCore.lean and finite/ReflectedGramSoundness.lean accept n=11 and k=8. The checked interface requires nonzero n and k and k≤8. A word uses three bits per unordered pair, so the 55-pair word occupies 165 bits in an unrestricted Nat. The seven hexadecimal vertex digits support all indices 0 through 10.

The existing prime keys are [2,3,5,7,11,13,17,19]. A factor's second field is zero for a variable and otherwise the subtracted color plus one. Every generated word, factor index and monomial key must use the same renumbering. The physical bridge must supply the eight positive, injectively ordered squared lengths and each decoded edge equality.

## Geometric premises

The source at73e3fd6b4bf03b9175dba97dfb727a2355f9c2ef fixes the bare eleven-cycle diameter graph. Its old penultimate edges have cyclic step four. There are exactly20 pairs at each of the eight shorter global distances. The odd diameter cycle and the half-lens argument exclude outsider-to-outsider penultimate pairs.

The two-contact and circle-cap arguments force a common-mate outsider. CommonMateGap.lean and MinimumRankSeparation.lean provide scalar comparisons, while the latter also includes general Euclidean Ptolemy statements. The explicit pair certificate atcf57532642762b5fe92c656933ddb80a7102d8a7 covers all55 old pairs. Their coordinate and indexing transport to arbitrary physical endpoint sets remains part of the complete assembly.

## Branch and rejection transport

The exact rejection census contains

| Rule | Leaves |
| --- | --- |
| Congruent-frame edge mismatch | 8710 |
| Circle merging | 2667 |
| Diameter-path order | 1752 |
| Radial order | 142 |
| Diameter direction and chord order | 125 |
| Frame-induced circle cap | 113 |
| Trapezoid products | 7 |
| Eight-point palette bound | 4 |

The ordinary and squared cone routines reject zero leaves in this completed run.

The generic coordinate primitives are geometry/ConvexRankGeometry.lean, geometry/CongruentFrameRanks.lean, geometry/HullCircles.lean and geometry/CyclicDiagonal.lean. They provide circle uniqueness, swapped-spoke circles, oriented-frame edge transfer, side separation and chord comparisons. A sound finite trace combining these rules, domain restriction, case splitting and the necessary circle/palette bounds is still required. The nearby original eleven/twelve-point trace modules have more specialized interfaces.

The accepted polynomial base consists of finite/ReflectedSparseCore.lean and ReflectedGramCore.lean, checked by the FourHue and AnchoredUpper runs. PlanarGram.lean and MixedGram.lean have an exact earlier acceptance at sourcecc23f70f46b9a13cad761e8c8bb482cf66646e8c, run47508894349, job145639367872. The current source blobs match that accepted source.

## Native replay and completion

The standalone runner at e48370a1a18bc9f21a994ccc8391c5963a3d02f0 embeds all27 source modules. Its120863 bytes have SHA25643f5b114795606c105816438a1d99e7511b2143ea193bb3e1eec6b4defc3d7fa. The109-case native replay is queued in workflow48270008934 and requested from the independent native helper.

The finite enumeration and its geometric soundness must both be assembled in Lean before this sector supplies a kernel-checked input to the unrestricted Erdős132 theorem. The exact seven- and eight-point child submissions retain their separate source, verification and publication ownership.
