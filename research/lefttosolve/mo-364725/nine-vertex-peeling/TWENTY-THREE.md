# Full 23-tetrahedron original case on nine vertices

Every integral-acyclic three-dimensional original on nine vertices with at most 23 tetrahedra extends on the same vertices. The new case is f=23.

A nonpeelable 23-facet family must already be a closed core, as the binary-independent families through 22 peel completely. The census at `35e505a8ce6542e6885f8a2430b62a2f2958b786` gives six such types. Four have a ternary top dependency, impossible for integral-acyclic X. The other two each have an actual prescribed-apex unit. Direct verification is in `check_nonpeelable.py` at `1a16e25f26b7a0468cac6dc30568ff44c5b5c70a`. That same verifier settles all nonpeelable cases at size 24. For the two permissible 23-cores with one additional tetrahedron, it finds 18 binary dependencies and 188 physical-unit extensions. The 47 newly closed 24-types split into 25 excluded ternary dependencies and 22 prescribed-apex units.

Assume now that the 23 top faces peel. For each apex a, exhaust the globally free off-apex moves, let c(a) be the number removed and h(a) the number of remaining off-apex tetrahedra. The general dependency lemma gives at least 15 moves in aggregate and hence total h(a)≤115−15=100. W01 applies if some h(a)≤9. At h(a)=10 the cap budget is at most 23−10=13.

If instead every h(a)≥11, all but at most one equal eleven and none exceed twelve. There are then at most 115−99=16 off-apex removals in aggregate. Consider the fifth facet in the global peel order. If its backward dependency set had at most three tetrahedra, their connected union would use at most six vertices. The fifth facet would contribute at least three deletions, improving the aggregate bound from fifteen to seventeen. This is impossible here. The dependency set thus has size four or five. In the four-cell case it uses at most seven vertices. At least two apices can remove all four cells, and one has eleven residual off-apex tetrahedra. Its cap budget is at most 23−4−11=8. In the five-cell case at least one apex can remove all five cells. If its residue is eleven its cap budget is at most seven, and if its residue is twelve its cap budget is at most six.

Connected residues are thus covered by three finite exact tests. For a disconnected residue each physical ridge component is supported on at least three tetrahedra: a one-tetrahedron component has no shared triangle; two distinct tetrahedra have at most one. Either small component is incompatible with full column rank after all exposed triangles are capped. Consequently every component of a disconnected residue of size at most twelve has at most nine tetrahedra, and W01's componentwise criterion applies.

The source version sharing the cardinality parameter across all three programs is `ffc87fa1cb16ab14da481cc1170f48bbb5b0f93a`. It also accepts the earlier ten-tetrahedron commands. All three integer audits completed successfully:

| Residual top cells | Maximum caps | Isotypes | Physical unit | Nonprimitive | Rank deficient | Primitive with no unit |
|---:|---:|---:|---:|---:|---:|---:|
| 10 | 13 | 18,708 | 622,134 | 11,753 | 1,495,213 | 0 |
| 11 | 8 | 448 | 12,626 | 7 | 3,689 | 0 |
| 12 | 6 | 101 | 2,226 | 0 | 215 | 0 |

For independent replay, in each row let h and b be the first two entries. Use `./apex_residue "$h" "$b" | ./canonicalize "$h" | ./physical_minors "$h" "$b"` and enable shell pipefail. The ten-tetrahedron run reused the 6,720 types already checked through twelve exposed ridges: the new exact-thirteen-only generator visited 189,835,294 states and emitted 3,868,651 presentations in 11,988 additional isotypes. The size-eleven and size-twelve full runs visited 29,053,738 and 16,158,959 states respectively. Their 142,242 and 29,785 presentations reduced to the recorded 448 and 101 classes. All ranks, indexed minors and gcds refer to actual signed boundary rows as detailed in PROOF.md.
