# Two bounded columns and an unrestricted third column

Every pair of positive roots a<b≤100000 is assigned to the unique bucket (b³−a³) modulo 15017. The cube map modulo 15017 is bijective. In each bucket we group by the full integer difference and take every triple of its representations with six distinct roots. Each resulting row of the output lists the lower column followed by the upper column, both in increasing order. Double-precision keys are exact integers below 2⁵³. Each recovered coordinate is cubed and checked against its original gap.

The enumeration covered all 4,999,950,000 pairs. It found 44,680 six-root strips, of which 8,124 are distinct after dividing their six roots by their gcd. No two of the 44,680 edges share a column. For each raw strip we additionally exhausted all positive integer third columns, with no restriction on any third-column root. Both implementations recovered exactly the 89,360 original columns, no others. The second choice of axis exchanges the middle and outer gap, so it uses a separate pair equation and different divisors. Cubing the other two entries verifies the whole proposed column. Each positive divisor h of Dq³ with h³<Dq³ satisfies (2x+h)²=(4Dq³/h−h²)/3 if it reconstructs a positive pair; this gives complete finite enumeration for each q with unrestricted numerator. Third columns can lie before, between or after the initial two columns.

For every primitive strip the XY enumeration additionally exhausted all denominators q≤64, with 519,936 strip-denominator presentations, 131,463,404 divisor candidates, 1,063,097 positive pairs and 1,039,872 old-column presentations. The outer pair independently completed q≤32. These are conditional bounds on a grid with two such columns. Grids with three larger columns and rational completions at other denominators remain possible. This is not an absolute-height record; the literature already reports a larger fully bounded nine-root search.

    node search.cjs atlas 100000 15017 strips.txt > replay-atlas.json
    node search.cjs close strips.txt xy,1,raw > replay-xy-1-raw.json
    node search.cjs close strips.txt xz,1,raw > replay-xz-1-raw.json
    node search.cjs close strips.txt xy,32,primitive > replay-xy-32-primitive.json
    node search.cjs close strips.txt xz,32,primitive > replay-xz-32-primitive.json
    node search.cjs close strips.txt xy,64,primitive > replay-xy-64-primitive.json

The archived CSV-like text of strips is regenerated from the first command. Compare the JSON output byte for byte with the corresponding files in this directory.
