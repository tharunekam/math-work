# Signed line consequences of equal plane memberships

The previous four bare-specimen tables ruled out 328,197 distinct pairs of projective arm and signed total. A fifth, disjoint table rules out 59,395 more. Together they rule out **387,592** such pairs in the rooted 323 translation case. They comprise 129,196 translation orbits of long Steiner lines and four short orbits. The new short direction is 484. Including the earlier unary tests, 133 previously unassigned directions are now known nonshort. At projective arm 1446 the five tables exclude 492 distinct signed totals.

## Conditional membership facts

Two independent calculations identify exactly the same equivalence relation on all 7,612,947 possible membership statements for 3,481 coplanar nonvector fragments. Each equivalence class uses its minimum flattened cell index as canonical identifier. The SHA-256 of that little-endian uint32 array is ddfe403b4d391148c762bff80bbf104763f29bb373b1ca7c0f6cd0f404781a93.

If two points of a prescribed Steiner line share a membership class for a plane, that class implies membership of the third point. A nonvector plane also cannot contain a full affine triple along a proved nonshort direction. These two implications alone prove 281 additional classes false and establish 385,813 excluded fragment/point incidences. The exact witnesses are in initial-implications.json.

The separate first point census of the second mandatory nine-point plane examined 1,818 potential additional points. A separate geometric replay verifies its 142 new exclusions and 1,714 nontrivial directed membership implications among otherwise open trials. The immutable source is e0b44634ad5149500b5ecadf52dc6fd72a36fae7 in the sibling directory nonvector-plane-1. It is supplied in original plane coordinates; registry fragment 2 has translation offset 892.

Combining these inputs proves 306 additional global classes false. The resulting tableau contains 386,520 excluded fragment/point incidences. Each step in integrated-implications.json states the class, fragment and supporting physical points. Its independently replayed output SHA-256 is 50999c336d424dc37372b66823afdc6de6ba0629f3113ae253bfb360f1e2b00c.

## Missing Steiner lines

For any known pair in a source fragment, a possible joining point excluded from its plane is impossible. The fifth table records 19,798 new long-line orbits and the affine orbit for direction 484, of which 83 signed totals are newly excluded at arm 1446. Each 40-bit record in implication-line-witnesses.json identifies the fragment, its pair and the physically precluded point. At direction 484 the witness uses fragment 622, points 1132 and 1256 and the hypothetical affine midpoint 891. All 19,799 physical records were checked independently.

Run `bash replay-bare-implications.sh /path/to/writable/executable/work-directory` in a research checkout that includes the sibling input. An optional second argument gives the path to that same immutable P1 record. The defect tables use LSB-first position 2187*r+t. SHA-256 of the fifth decompressed bitmask is 6b8ec3da2231437b516d1f50e6db60ea2349bbc1c841fcc816dc4c51cc83c382. These results remain necessary conditions for this rooted specimen; the unrestricted upstream theorem is open.
