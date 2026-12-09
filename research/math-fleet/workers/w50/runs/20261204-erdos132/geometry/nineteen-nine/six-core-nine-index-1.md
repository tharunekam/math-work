# First refinement of the moving six-core index

The initial 831-entry index contains every six-site subset with at most six distances in a saturated nine-site seven-distance board inside the specified fourteen-site eight-distance subboard.

The 289 complete moving receipts listed in `six-core-nine-index-1.json` all use that initial index. Their exact finite grades have zero open cases. Every complete nine-site output is closed by the original 57-pattern physical census, the separate six-core1048 grade, or `six-nine-moving/seed-additional-nine-grades.json`. The last file contains seven additional finite nine-site patterns, all excluded at fourteen. The1048 pattern has maximum order fifteen under nine distances.

It follows that those 289 templates can be removed simultaneously. The resulting index has 542 templates. Its dependency records pin every source receipt to commit dfb18178a79048c38c1c443f6bd7e71939fe0dcd. Its three direct grade references are recorded with their commits. Thus this refinement depends entirely on checks performed with the larger initial index.

The elementary follow-up enumerates full six-spoke profiles using all seven labels and requiring each six-site deletion to lie in this refined index whenever it has at most six labels. A full distance profile to noncollinear marked sites determines at most one point. Three outside sites are needed, so a complete domain with fewer than three profiles is impossible.

The complete first profile pass excludes five further templates, with IDs 2, 82, 282, 295, 6162. Each has zero allowed full profiles. All other entries retain three explicitly recorded profiles, and their algebraic checks continue. The source is `six-core-profile-bound.cjs`, and all 542 records are in `six-core-nine-profile-bound-1.json`.
