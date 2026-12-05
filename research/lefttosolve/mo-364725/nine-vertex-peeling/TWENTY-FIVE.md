# The nine-vertex original through 25 tetrahedra

On nine vertices every terminal off-apex chart with at most 13 tetrahedra yields an integral completion, independently of the number of apex faces. Hence every (9,3) original with at most 25 tetrahedra extends, whether or not it admits an initial global elementary collapse. Some vertex is avoided by at most floor(5·25/9)=13 old tetrahedra.

For h≤12 use ACTIVE-ROW-RANK.md. If h=13 and H is disconnected in physical ridge adjacency, every nonempty block contains at least three columns; a one- or two-column block has insufficient shared physical triangle rows for binary independence. Each block then has at most ten tetrahedra and its active column coordinates in E have rank at most ten minus two by the same counting proof. W01's componentwise rank bound applies.

For connected H with h=13, let b count all singleton triangles in H, c the additionally deleted shared triangle rows and t the number of remaining shared rows. Whenever t≤h+9 W01 applies directly. Otherwise ACTIVE-ROW-RANK.md gives b+2c+S≤6, where S is the total valence excess over two on all shared triangles. In particular b+c≤6. The finite test below examines every connected full-binary-rank H through that effective cap budget and every eligible row deletion that could leave t≥23.

```console
$ set -o pipefail
$ ./apex_residue 13 6 | ./canonicalize 13 > types13.txt
visits=60053749 presentations=176354
presentations=176354 isotypes=480
$ python rank_filtered_minors.py types13.txt 13
{"counts": {"binary_deficient": 2, "eligible_isotypes": 25, "first_actual_unit": 71, "isotypes": 480}, "h": 13}
```

The thirteen-cell type stream has SHA-256 `d058528c3e9c495d319209bb48b301361570857b51ce69acda4e7c0866c58c6a`. The generator, isomorphism canonicalizer and physical rank-filtered verifier are jointly present at `31917e50bdc529a4c2fc74fcc30a6383ff6b8bf1`. The verifier takes physical signed triangle rows. In every surviving binary-independent matrix its first binary row basis already has determinant ±1 by independent fraction-free integer elimination. This proves the stated finite range without an exhaustive enumeration of all globally closed 25-cell cores. The latter census addresses a separate size question with arbitrary allowable vertices.
