# All sixteen through twenty-five distinct digits give two rare distances

At a conjugation-stable F25 place with Frobenius conjugation, let the n Euclidean sites have distinct digits in a normalized integral chart. Then at least two true distances have between one and n unordered occurrences for every 16<=n<=25. This statement has no restriction on the number of distances or on equilateral triangles.

A single residue norm has six directions, hence contributes at most 3n unordered edges. Three abundant true lengths there would give at least 3(n+1) edges. Thus each bank has at most two abundant lengths; globally there are at most eight. The Euclidean diameter is rare. If it were the only rare true hue, there would be at most nine true lengths in all.

When there are at most eight lengths, SIXTEEN-CLASSIFICATION.md and EIGHT-DISTANCE-CLASSIFICATION.md classify all cases and give at least three rare lengths. At sixteen and seventeen, eight abundant lengths already require more than all available pairs. Otherwise the lone remaining case has n>=18, nine lengths, eight abundant, and a diameter. Each of the four banks must have exactly two abundant lengths. The diameter bank therefore alone has three true hues. Normalize an edge of that bank to 0,1.

Above the first residue digit there are two charts, as in SEVENTEEN-DIGIT-LIFTS.md. The first-motion tangent chart is impossible independently of equilateral-freeness in this nine-hue budget. Indeed the existing eighteen-site tangent calculation in EIGHTEEN-DIGIT-LIFTS.md, using all 6,000 portfolios and allowing all monochromatic triangles, forces the correction to be affine. A nonaffine correction has a witness with both anchors and at most two other sites, retainable in eighteen. Every residue direction occurs. The slope calculation shows both codes split at each of the three ordinary two-hue norms. Those codes thus each identify an individual actual squared length. For any eighteen-subset the connected-basepoint test in EIGHTEEN-DIGIT-LIFTS.md supplies a step a and its double in the known norms for which each directed increment is constant. There is a parallel line with at least four sites. On that line the two double-step identities give 5d(a)=0, impossible for distinct physical points. A larger putative support inherits the contradiction on an eighteen-subset, using the global one-to-one code identifications.

For the ring chart, retain both anchors when extracting eighteen sites. Only 26 padded palettes can occur out of 6,000. For each larger support search all cliques in their graphs. Deduplicate the anchored lifted lists occurring in multiple palettes. In each ordinary bank with two observed codes, both code frequencies must be at least n+1; if only one code occurs it must carry at least 2(n+1) edges. The diameter bank needs at least 2(n+1)+1 edges. With three observed codes it needs two of frequency at least n+1, and with two observed codes it needs either two of frequency at least n+1 or one of frequency at least 2(n+1). These are necessary conditions even if different true lengths merge into the same observed code. No candidate satisfies all four bank tests.

| n | Distinct anchored ring cliques | Meeting the four bank total lower bounds | Meeting the individual code frequencies |
|---:|---:|---:|---:|
|18|53,392|468|0|
|19|8,122|7,891|0|
|20|778|778|0|
|21|36|36|0|
|22–25|0|0|0|

Run `node eight-abundant-single-grade.mjs`. The proof and finite arithmetic are conventional. A full Lean proof relating arbitrary physical coordinates, the local charts and the frequency enumeration is pending. This is a theorem about single-grade configurations; general configurations can have repeated residue digits.
