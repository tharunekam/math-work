# Choosing additional line sums directly from small cubes

Enumerate all coprime 1≤a<b<c≤65. For S=a³+b³+c³ use its largest cubic divisor d³ and write S=Kd³. There are 3,835 classes outside the preceding 25 line sums with at least two distinct normalized positive triples. Select 160 classes by descending number of such seeds, then increasing K. Each selected K additionally gets its signed coprime seed triples from the box between −65 and 65. All code, including this selection, is self-contained.

The chord/tangent construction and unrestricted third-row test produced 26,461 positive rational rows and exhausted 18,665,088 pair alignments. Of the tested orientations, 21 survived the first seven finite-field tests and all were evaluated exactly. None yielded a positive nine-distinct-root grid. In the JSON the generic field archived_rows here counts rows in the newly generated small seed table. Results apply to this generated pool.

    node varied.cjs > replay-varied.json
    cmp varied.json replay-varied.json
