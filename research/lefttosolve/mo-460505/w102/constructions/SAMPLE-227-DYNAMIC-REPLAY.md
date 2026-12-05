# Replaying all 3,067 fixed-seed exclusions

The independent trace audit covers every one of 4,212 placements in the sample-227 orbit-0 first-host domain. A seed forces a hull of at least 28 points in 54 cases. In another 3,013, the joint fragments force at least 28 points, making their 27-point planes distinct. Their three shared points then determine a line. Its translates force a noncollinear triangle to generate at most nine points. Every inferred line is inserted after the proof that its two planes are distinct.

The [case partition](sample-227-fixed-seed-partition.json) records the complete exclusion and complement masks, their SHA-256 digests, and 76,675 individually replayed joins. Its 1,145 remaining cases are the input to a [separate adaptive search](https://github.com/tharunekam/math-work/actions/runs/47503598303). Case 8 already has a direct 28-point obstruction starting from triangle (0, 15, 56). [Case 8](https://github.com/tharunekam/math-work/commit/a8b55ddc260a1e4b4edbd067f69fe71aa4dfc6a6)

From the constructions directory, decode the archived traces, check their SHA-256, and run the standard-library verifier. The verifier compares the complete partition with the archived one and prints the replay statistics. The compressed certificates use 920 distinct trace templates. Cases sharing a template still have their joins verified separately against the corresponding incidence tables.

```sh
base64 -d sample-227-fixed-seed-traces.json.gz.b64 > sample-227-fixed-seed-traces.json.gz
echo '1053dc4d2027ec5eac8c5959b4163bdd5ff90fbb812ffeb6f788727c9c164ab0  sample-227-fixed-seed-traces.json.gz' | sha256sum -c -
python3 verify-sample-227-fixed-seed-traces.py
```

The original Node and Python implementations independently agree on the same sorted exclusion IDs. [Original receipt](https://github.com/tharunekam/math-work/commit/80543e5ea3bc4212ae1300648a6e770fd5a0ccea) · [Trace verifier](verify-sample-227-fixed-seed-traces.py) · [Lossless archive](sample-227-fixed-seed-traces.json.gz.b64)
