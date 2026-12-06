# No sixteen-label invariant section in the (3,3,1) translation model

**Theorem (conditional).** Under the hypotheses of CHART-NORMAL-FORM.md, every invariant section contains at most 15 exterior orbit labels. This excludes every size-16 section, not just those with a saturated local parent. This does not settle the regular translation model or MO 460505.

## Complete local catalogue
The previous NO-NEAR-SATURATED-SECTION.md supplies the upper bound 16. The layer bound six and triple bound fifteen give exactly the sorted candidate profiles 6631, 6622, 6532, 6433, 5533, 5443, 4444 (sum sixteen; every three sum at most fifteen). Normalize the section to height zero by a height shear. Normalize the two largest layers (ties broken by chart order) by independent translations in A; a linear map T -> A realizes both translations simultaneously. Enumerate all chart assignments of the profiles, both normalized largest masks, and every compatible submask of the two remaining layers. The physical orbit layer and cross tables are those of the previously audited 17-label catalogue. No assumption of extendibility is used.

| Fixed quadrangle Q | 6631 | 6622 | 6532 | 6433 | 5533 | 5443 | 4444 | Total | Centralizer classes |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
|1,3,9,13|108|162|1296|540|648|0|0|2754|51|
|1,3,10,14|324|486|3888|1620|1944|0|0|8262|51|
|1,4,10,13|648|1026|7776|3240|3888|0|0|16578|159|

Apply the commuting maps and exact normalization of SINGLE-SECTION-CENTRALIZER.md. The generator traverses the complete normalized catalogue, checking that every image is in the catalogue and retaining all tied minimizing shifts. All 27594 patterns belong to 261 classes. For 258 classes there are direct two-label deletions from the six known 18-label local representatives; for the remaining three there is not even a 17-label local parent. Each of the former has exactly two individual one-label extensions in the local relaxation. The exceptional Q=(1,4,10,13) tuples are (2368521,811013,10240,136), (3285009,69206016,884742,33280), (18,40,2756641,3213569), of class sizes 9,36,9. These 54 assignments must not be omitted from the full search. Direct deletion representatives are useful because they preserve the original exact incidence cut in the same coordinates.

Exact generator: verify-sixteen-label-sections.mjs at c4d56f11a7dc4054cee569ae491af2b422b63598, blob 89cb99f594653c71260f3bb925f5ae0e659a39bc. The complete generated representative manifest, including class sizes, direct deleted labels and parent indices, is sixteen-section-representatives.json at d7ed7641ddf30c73730f5d1defc15ca44c56eca7, blob 6a44eafcbfd6b09cc9f90398b49cfc0d35d4d62d. The generator ran to completion three times, twice producing the same recorded counts and once producing the published manifest. It is a replay of the pinned predecessor with new exact enumeration, not a separate implementation of that predecessor.

## Exhaustive full-cap extension
Each representative fixes 52 distinct cap points (four H shorts and 16 exterior triples). To reach the required 112 points, select 20 of the remaining exterior orbit labels. None can be in the zero section because the previously established bound is 16. As in the preceding obstruction, start with all 216 nonzero-height labels and retain precisely those which separately form a cap with the base. Every pair of retained orbits is compatible exactly when none of the projective directions [x+y],[x-y], for x from the first orbit and y from the second, lies in the base or either of those two orbits. Indeed, any violation of the cap property not already excluded by the separate-orbit checks must use at least one point of each orbit. This mixed-pair test is equivalent to the full base-plus-two-orbit test. It was directly compared on every pair for the three exceptional classes. For a compatible pair, record all candidate orbits containing any of these sum or difference directions; selecting any such third orbit would violate the cap property. Thus the remaining cap constraints are exactly the compatible-pair graph and its forbidden triples.

The search uses chart limits twelve, layer limits six, and all nine section limits sixteen, subtracting the fixed labels from every capacity. It uses the same integer hyperplane cuts as the 17-label obstruction for direct deletions of parents 0,1,5. The verifier checks the coefficient bound on every base point before requiring an exterior witness of each cut; no extension of an excluded parent is presumed. The other classes need no cuts. The two exact searches traverse the same graph with different color order and witness handling, as described in NO-NEAR-SATURATED-SECTION.md. Greedy coloring gives a valid clique upper bound; capacity pruning and forbidden triples remove only impossible selections. No node limit or floating-point test is used. Neither search assumes any host assignment beyond the already established incidence inequalities.

| Scope | Classes | Primary clique nodes | Secondary clique nodes | Surviving selections |
|---|---:|---:|---:|---:|
| Parent 2 and all three exceptions |30|3834|5345|0|
| Parents 3,4 |102|21156|46410|0|
| Parent 5 |27|12763|9009|0|
| Parent 1 |51|49115|268743|0|
| Parent 0, classes 1-17 |17|86119|272645|0|
| Parent 0, classes 18-34 |17|85099|285651|0|
| Parent 0, classes 35-51 |17|74844|197368|0|
| Total |261|332930|1085171|0|

All seven runs completed with zero leaves in both traversals. A separate exact manifest comparison extracted the representative tuples from the seven committed sources and verified they form a disjoint partition of all 261 tuples in the generated manifest. Therefore no class or exceptional pattern remains. The searches share the geometry and are not independent implementations of the entire reduction.

## Immutable replay files
Execute each with Node, no packages:
- verify-sixteen-sections-parent-2.mjs: bd16e487e34eb60beae0813f257aab510085550c, blob 617226b9478fa0449ec4e70cfdb89b124c806026
- verify-sixteen-sections-parents-34.mjs: 5bbcfcb2d129537e63349fe5ba50ecd865b59623, blob 60d7dbc1b1f3929cd4067c98ece7558bc0f6f276
- verify-sixteen-sections-parent-5.mjs: 1c1b51e3868014f5dca1e9973f395ae447b62126, blob cd2473cba77e093df784a0f540d87e3e819f055d
- verify-sixteen-sections-parent-1.mjs: b377ec1b970ee74567c0a5321b8408552e78e340, blob b1f35e6f8b459c91886fc92b76c5fbc6e97777cc
- verify-sixteen-sections-parent-0-01-17.mjs: 990596e34982eb3f397bedc6abea492478723064, blob c4fb8c818728a68f9aad7b72be26cb6917362658
- verify-sixteen-sections-parent-0-18-34.mjs: bc019a988129cdc2798f67270a12f4f5900dbc49, blob 6f800bf3e08b962d505ab8219347f134ed51f683
- verify-sixteen-sections-parent-0-35-51.mjs: 21d0c619084994b9b9c66586b47ce4899d2e78ec, blob 5175d223bb8a88b7ee83d3465a5eef47d9260808

The separate direct-geometry exceptional replay verify-exceptional-sixteen-sections.mjs at bbe0f917749561cd16caff4e0c411dbb75774343 (blob bc45c21374550f364dd65934c6bcd2d2a8b7dcbe) also yields no leaves. The source texts were compared with their immutable readbacks. An initial larger unoptimized search timed out and is not used. A concurrent Contents write conflict was resolved by checking that the destination did not exist before retrying. No construction interval was reassigned. Further work concerns all invariant sections of size at most fifteen, other translation geometries, and the unrestricted existence problem; no root proof or official Lean verdict is claimed.
