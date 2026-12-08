# Rational rectangles from asymmetric square cores

The two searches examined 4,848 different primitive asymmetric root quartets. The search yielded 966 distinct five-label sets beyond the previous 489-class registry. Each has four explicit rational offsets. No complete five-by-five rectangle occurred in the domains of the two graph searches.

| Largest core root | Root denominator | Cores | Exact graph edges | Mixed rectangles | Additional affine-square classes |
| --- | ---: | ---: | ---: | ---: | ---: |
| 1 through 60 | ≤240 | 370 | 841,896 | 117 | 94 |
| 61 through 180 | ≤360 | 4,478 | 17,436,658 | 1,244 | 872 |

For each quartet of coprime roots (0<a<b<c<d) with (a^2+d^2=b^2+c^2), use row anchors (0,c^2-a^2) and column anchors (a^2,b^2). Equivalent values of (min(ad/bc,bc/ad)) were represented by the quartet with smallest (d), breaking ties lexicographically. The denominator bounds apply in these selected coordinates. Given anchors (A<B), every rational label has the form (t=(n/q)^2-A), where ((v-n)(v+n)=(B-A)q^2), (n,vgeq0), and (gcd(n,q)=1). The graph enumerates positive factor pairs including equality, admitting negative labels whenever the sums remain squares.

Square-residue bit sets reject impossible cross edges. The remaining edges pass an exact signed-integer square test. A common third neighbor for a three-by-two subgraph would give all 25 cells. Graph searches ran in 5.043 and 130.384 seconds. The independent unsieved verifier recovers both orientations for the test core ((2,5,10,11)) with 1,852 edges at (qle240), and 2,826 at (qle360). The two raw transcripts contain no wholly integral five-by-four rectangles in these charts.

Among the 94 pilot shapes, 70 have both a normalized star height greater than 7,000 and a smallest primitive row/column gap above 1,000,000. The same test holds for 765 of the 872 additional shapes in the second band. The eligible height is the largest numerator of the reduced ratios of the maximum cell root to another root in its row or column. The gap test scales all roots to primitive integers first. These tests compare against the corresponding public finite domains. They establish no unrestricted nonexistence.

## Direct fifth-column extension

Each raw rectangle has an orientation with five labels ([0,D,s_1,s_2,s_3]) after translation. The engine tests every new candidate (z=(n/q)^2) satisfying (z+D=(v/q)^2) for a specified consecutive band of reduced denominators (q). The five-label charts retain their original small gap even when the primitive normalized heights are large.

For (Dq^2) odd, factor (P=Dq^2), and set (n=(P/l-l)/2) for every positive divisor (llesqrt P). When (4mid Dq^2), take (P=Dq^2/4) and (n=P/l-l). The case (Dq^2equiv2pmod4) has no solutions. For each prime dividing (q), a reduced (n/q) requires its entire prime power in (P) to appear on just one side of the factor pair. The program checks the final gcd explicitly. Modular filters count the roots at zero as square residues and pass at primes dividing a denominator. Exact integer square tests decide every survivor. Multiple five-label charts sharing (D) share factorization work.

The pilot contains 117 distinct direct charts; the second band gives 1,217 distinct charts from 1,244 printed rectangles. Positive-control runs over the original denominator bounds recovered each of their four known columns, totaling 5,336 independently verified hits. Searching beyond those bounds through (q=10,000) checked 303,767,479 chart-candidate pairs, 12,408 of which passed all modular filters. None passed all five exact square tests. Later denominator bands carry individual receipts. The counts refer to charts, which can include different coordinate presentations of the same marked shape.

## Replay

Run from a checkout root. All relative paths below refer to the decompressed artifact files; use `gzip -dk *.gz` in the artifact folder first. Python 3.10+ and a C++17 compiler with signed 128-bit arithmetic are required.

```sh
d=research/square-additive/asymmetric-cores
p=research/rational-fifth-row
prior=research/square-additive/diagonal-extensions
g++ -O3 -std=c++17 "$d/asymmetric_graph.cpp" -o "$d/asymmetric-graph"
g++ -O3 -std=c++17 "$d/asymmetric_direct.cpp" -o "$d/asymmetric-direct"
python "$p/asymmetric_plan.py" --upper 60 --output "$d/replay-60.cores"
python "$p/asymmetric_plan.py" --lower 60 --upper 180 --output "$d/replay-180.cores"
"$d/asymmetric-graph" 240 < "$d/replay-60.cores" > "$d/replay-60.raw"
"$d/asymmetric-graph" 360 < "$d/replay-180.cores" > "$d/replay-180.raw"
python "$p/verify_asymmetric_core.py" --core 2 5 10 11 --q 240 --raw "$d/replay-60.raw"
python "$p/asymmetric_report.py" --raw "$d/replay-60.raw" --plan "$d/replay-60.cores" --q 240 --elapsed 5.043 --known "$prior/diagonal-prior-external.json" "$prior/novel-diagonal-1000-480.json" "$prior/novel-diagonal-2500-480.json" "$prior/novel-diagonal-1000-900.json" "$prior/novel-diagonal-5000-360.json" --new-seeds "$d/replay-60-seeds.json" --receipt "$d/replay-60.json"
python "$p/asymmetric_direct_input.py" "$d/replay-60.raw" --native "$d/direct.in" --json "$d/direct.charts.json"
python "$p/asymmetric_direct_run.py" --bin "$d/asymmetric-direct" --inputs "$d/direct" --out "$d/replay-direct" 241 10000
```

For the second band substitute its plan, raw transcript, original denominator bound 360, and 130.384 seconds. Append the pilot's 94-seed file to the five known registry inputs before generating its receipt. Each compressed seed table includes exact root values and the rational transformations back to the original graph coordinates.
