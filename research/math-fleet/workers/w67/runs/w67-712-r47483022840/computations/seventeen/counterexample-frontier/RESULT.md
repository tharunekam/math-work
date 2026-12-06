# A seventeen-colour template above five ninths must have exactly 404 ordinary triples

Write E for ordinary triples and A for repeated-colour arcs. Write H for missing triples that have no outgoing fork. A tetrahedron-free template has disjoint forks and
E+H+Σᵥ choose(dᵥ,2)=choose(n,3), where dᵥ is the outdegree. The tangent inequalities 5d≤choose(d,2)+15 and 6d≤choose(d,2)+21 hold at every integer d≥0. They give E+5A≤800 on sixteen colours and E+6A+H≤1037 on seventeen. Deleting a colour preserves each remaining triple's ordinary, fork or hole status.

The finite deletion bound 2E+A≤911 and the strict density threshold 2E+A≥910 leave E≥403. The ordinary maximum is 405. For each of the 2,028 published 405-edge extremizers the arc search gives exactly 96 arcs as its maximum. Thus E=405 contributes at most 906.

If E=403 and 2E+A≥910, retain exactly 104 arcs. Integer convexity gives H≤10 in the resulting template. Every sixteen-colour deletion has at most ten holes, hence at most 333 ordinary triples by the unrestricted eleven-hole census. For the deletion write e for its ordinary count and a for its arcs. Then

    3e+2a ≤ 1179.

For e≤330 this follows directly from e+5a≤800, and e=331 gives a≤93. The 332-edge exclusion gives a≤91 at e=332. At e=333, the 92-arc exclusion gives a≤91. The 91-arc exclusion at ≤10 holes sharpens this to 90. All cuts here apply to the original deletion with its retained arcs. Summing the displayed inequality over the seventeen single deletions gives 3·14·403+2·15·104≤17·1179. The two sides are 20,046 and 20,043, a contradiction.

Consequently any equally weighted seventeen-colour template whose density exceeds 5/9 has E=404, and exactly 102 or 103 arcs. This is a finite obstruction. It relies on the published ordinary extremizer roster and the native finite-search receipts. It does not settle the limiting density.

If the unrestricted E333/A91 case is subsequently excluded, then every sixteen-colour deletion obeys 4e+3a≤1603. For e≤331 this follows from the tangent and the integral bound at e=331. For e=332,333,334,335 the respective arc bounds are 91,90,89,85. This conditional strengthening would exclude E404/A103 because 4·14·404+3·15·103=27,259>27,251=17·1603.
