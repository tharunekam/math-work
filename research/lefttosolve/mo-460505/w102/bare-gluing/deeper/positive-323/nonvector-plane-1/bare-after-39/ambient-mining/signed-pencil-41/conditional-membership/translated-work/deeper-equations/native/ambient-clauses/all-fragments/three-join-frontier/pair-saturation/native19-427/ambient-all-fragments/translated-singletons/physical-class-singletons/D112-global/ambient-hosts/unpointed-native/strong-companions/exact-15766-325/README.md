# Physical vector-host exclusions under D(112) = 1637

These certificates concern rooted specimen 323. Native group 15 is the obligation on ordinary direction 15. Its original unpointed catalogue contains exactly one marking of physical vector 3-space 15766, with stable ID 1572 and quadrangle 325. Group 45 is the analogous obligation on ordinary direction 45. Once host 15766 is selected, 83 markings on 16 geometries can cover group 45. Their actual thirteen projective directions are listed in `group45-coordinate-partition.json`.

The first seven complete case trees rule out IDs 322, 323, 324, 325, 326, 384 and 390. The first three cover every marking of physical host 1200, and ID 325 covers every marking of host 1201. Therefore every completion with D(112) = 1637 that contains physical host 15766 excludes physical hosts 1200 and 1201. The same mark is recognized by the original signed condition D(889) = 261. The numerical native-carrier argument and ten ensuing signed exclusions are in `signed-consequences-seven.json`.

## Frozen inputs

The original geometric catalogue is in `../unpointed-catalogue.json` relative to the parent `strong-companions` directory, at commit `fc63c5fd936c75f0c83baa36f3ac477bdaaa1106`. Base64-decode its `files["full-unpointed.txt"]["zlib_base64"]` field and decompress using zlib.

The 26,582 signed orientations over 10,421 individual physical markings are in the parent directory at commit `7b370ed323ba10e43c14cf26323506064bd6e768`. The 1,481,810 bare companion conflicts are incorporated into the orientation input and the 2,987 short-pair list. Restore these files without changing their original axis indexing.

```sh
python -c 'import base64,json,pathlib,zlib; p=pathlib.Path("../unpointed-catalogue.json"); pathlib.Path("full-unpointed.txt").write_bytes(zlib.decompress(base64.b64decode(json.loads(p.read_text())["files"]["full-unpointed.txt"]["zlib_base64"])))'
base64 -d signed-families.txt.xz.base64 | xz -d > signed-families.txt
```

Run those commands in the parent `strong-companions` directory. The SHA-256 digests of the geometry, restrictions and orientation catalogue appear in every full case record and both replay programs.

## Generate and independently verify a case

Run the following from this directory. The final argument of the direct checker identifies the fixed group-45 row when it reads uncompressed binary data. The fixed group-15 row 1572 is inserted by the checker.

```sh
node signed-exact.mjs ../full-unpointed.txt ../constraints.txt ../signed-families.txt 384 1000000 /tmp/native-384.bin
node check-preorder.mjs ../full-unpointed.txt ../constraints.txt ../signed-families.txt /tmp/native-384.bin 384
```

The first program emits the mandatory group chosen at each node in preorder. Its output includes every still-unexplored prefix if the supplied node allowance is exhausted. The separate verification routine recomputes every admissible child of each recorded group from its point incidences, fixed signs, current ternary cap, and all surviving table orientations. It rejects incomplete and surplus streams. The C++ reconstruction gives another complete replay through `reproduce-cases.py`.

For stable row 384, all 276,843 preorder nodes and 147,805 empty domains must be recovered. The raw stream SHA-256 is `47395db409a5e97c9d827a12993ff9e37dc3dbbdb5985061e06c9dab711e4eb9`. Complete expected streams for all initial cases are pinned in `preorder-seven-sha256.json`.

An individually selected physical marking must retain at least one of its local signed orientations. Every companion clause contains a short literal, and each pair of selected native planes can share only a short direction. This permits independent sign choices at the selected planes after their compulsory short directions have been fixed.

The conservative hosted branch fixes group 15 to 15763/808, so its completed and continuing cases are disjoint from this entire branch.
