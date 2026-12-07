# Positive native packings under the 2,987 short-pair constraints

For rooted specimen 323 under D(112)=1637, two explicit partial packings cover 27 of the 37 native obligations. Each selects 26 different vector planes and 234 distinct ordinary projective axes. One selection uses 61 short axes and the other 58. Both satisfy the 908,233-cell signed cutoff and all 2,987 independently proved short/short prohibitions, including pair tests among selected hosts and with the fixed shorts 1, 755, 778, 909 and 967.

The two witnesses cover different sets of 27 native obligations. The group lists, explicit projective axes of all selected planes, four marked axes on each, and the nine other directions on each appear in warm-27-verified.json and eject-27-verified.json. The selected compulsory D112 plane is host 105163 with quadrangle mask 2566. This marking witnesses two native obligations.

The previously published 27-group selection violates three of the newly known short pairs. Removing marked planes (29229,5168), (32124,646), and (53294,4146) recovers a verified 24-group subset. The two stronger 27-group witnesses arose by replacing hosts, starting from repaired selections. The original bank had 10,476 numbered markings. The 908,233-cell restamp eliminates 22, and the intrinsic new short-pair tests eliminate 33 more, leaving 10,421. The heuristic uses the original stable IDs and also rejects incompatible pairs between distinct selected markings. It maintains the no-three-collinear cap condition on the whole selected set of short axes.

## Explicit signed tables

The separate sign reconstruction checks the allowed signed bitmap and every original specified signed direction before enumerating the 13-entry tables. For each selected host, its nine nonshort axes partition into three signed long orbits. The four remaining axes have zero sum. The tables on intersecting hosts agree on every common axis. A second implementation replayed 9,126 unordered pair joins and 8,112 translation-normalized noncollinear triangle closures in each 27-group witness, using the original seven-coordinate arithmetic. The complete tables are in warm-27-signed.json and eject-27-signed.json.

The larger bare corpus includes short/long prohibitions as well as short/short prohibitions. When all 1,481,810 unordered prohibitions in that corpus are applied, five markings of warm-27 and one marking of eject-27 have no compatible local signed orientation for those fixed unions of shorts. Removing the single failing eject-27 marking (1265,1049) gives an explicit stronger 26-group witness. It contains 25 planes, 56 short axes, and 225 ordinary axes. Its local Steiner tables prescribe 280 distinct signed physical axes. A full second replay tested 8,775 unordered joins, 7,800 normalized noncollinear triangles, and the complete directed input stream of 1,483,565 bare companion records. See all-pairs-26-verified.json and all-pairs-26-signed.json.

These are positive results for finite partial native selections. Completion of all 37 native obligations and extension to the full incidence model remain open here.

## Reproduction

The geometric verifier reads the original numbered host spaces, native group data, compulsory host, original signed assumptions, and the 22 restamped losses from the shared restored-native-pilot directory. The pair graph and the complete signed-companion source are the checked bare-short-short-2987.json and bare-pairs.json from the bare-companions archive. The geometric verifier checks the underlying exact host-space and group-table SHA-256 values. The signed replayer checks the entire decoded signed mask and, when supplied, the complete signed-companion stream.

```sh
python verify.py warm-27.txt /path/to/bare-short-short-2987.json warm-27-verified.json
python sign-witness.py warm-27-verified.json warm-27-signed.json
node verify-signed.mjs warm-27-signed.json warm-27-verified.json

python verify.py all-pairs-26.txt /path/to/bare-short-short-2987.json all-pairs-26-verified.json
python sign-witness.py all-pairs-26-verified.json all-pairs-26-signed.json --all-companions /path/to/bare-pairs.json
node verify-signed.mjs all-pairs-26-signed.json all-pairs-26-verified.json /path/to/bare-pairs.json
```

The complete signed orientation export for the 10,421 strict geometric rows contains 26,582 local options and 18,053 normalized long families. For each family it records the incompatible short axes from the full physically proved corpus. For each original stable native row it records the three long families of every possible signed local table. The schema and decoded SHA are in signed-family-summary.json. This table lets other searches test signed feasibility independently of the constructor.
