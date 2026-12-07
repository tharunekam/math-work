# Conditional support 24 in specimen 323

Assume the original seven-dimensional translation construction has `D(1297)=33`. Complete enumeration of its two possible primary signed tables forces original native support 7, row 1351 (primary template 1660). The exact 60 remaining support-19 domains contain 226 distinct possible rows for compulsory support 24. The immutable inputs are recorded in `domain.json` and `complete.json`.

Of those 226 rows, 43 give a direct signed-join contradiction and 64 give a translated-plane contradiction. Each of the 107 certificates starts with the fixed primary table and the proposed support-24 table. The remaining 119 rows pass the recorded tests. In the 60 source domains this removes 1,105 of 2,518 incidences. The smallest remaining domain has eight rows.

The original support-24 Bose triple is `[245,27,9]`, with signed sum 281. All 226 signed tables make all four directions of its projective line `[45,263,281,299]` nonshort. Thus any vector plane carrying a long signed orbit whose projective support meets this line must be the same vector plane. Across the 119 remaining rows, 554 individual native signed cells occur. Applying the incidence criterion to all 1,453 projective lines through the four directions gives 118 additional conditional long orbit exclusions, all three physical directions new for each. The signed mask increases from 1,575,253 to 1,575,607 cells. Its raw SHA-256 is `756d9eecaee82bc006e9b63e83d47b2f488e17fd7ab5fde1e65e178944d06e64`.

The full physical membership input is bound to SHA-256 `794bf483ceee6e7655a63f9201e4be6bfa748c64f5e450464b0c074092e61954`. The baseline signed mask is `../unique-primary-1660-forbidden-cells-full.json` at commit `28037a1f8fd8131771ff20d91bbcc5fef196696e`. The previously established complete coverage of the other primary is `../primary1664-exhausted-121.json` at `ca0eea2e79f9152431033d29a2dcc151e27d2deb`.

Run these commands from this directory on a frozen W102 checkout:

```sh
node verify.mjs verify complete.json
python3 project.py complete.json ../unique-primary-1660-forbidden-cells-full.json
```

The JavaScript program rebuilds each signed native table, reconstructs its conditional physical flags and checks each positive contradiction. Its search mode `node verify.mjs search LO HI fresh.json` writes a previously unused filename for the half-open ordinal range. Node 24 or later is supported. For bounded-memory replay `W102_NATIVE_59984` may point to the exact 3,299,120-byte packed original native table with SHA-256 `1d3051bff86a057d68b3fc561c6115905b9fc2115d6d1ce052eed967df4fa5f5`. The Python command independently generates every relevant two-dimensional vector span before recomputing the 354 additions and final mask checksum.

At this stage the total on direction 281 has 64 surviving possibilities. Of these, 35 force a single signed native table. The separate catalogue `single-carriers.json` lists the 18 line hypotheses whose unique support-24 table became determined specifically by the 107 geometric exclusions. These are implications within the assumed D(1297)=33 construction.
