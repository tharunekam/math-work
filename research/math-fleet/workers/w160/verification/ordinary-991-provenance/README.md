# Ordinary Lean modules for the ten-class weighted theorem

The final assembly at `3fc00dd6f137b9b321441f6398ab1ba6149a559f` imports 991 ordinary modules. The other 15 cells enter through the geometric transfer. Every ordinary module exports `W160TenRootN.sparse_root`. The generated arrays represent the vertices of one cell in the archived triangulation. The assembly converts those arrays to its common vertex table by Lean reduction. All 991 source modules total 30,751,887 UTF-8 bytes.

| Source family | Ordinary cells | Evidence |
| --- | ---: | --- |
| Original subdivision packets | 532 | Run 47539882189, eight successful original shards |
| Original checkpoint and the two facet mixtures | 350 | Run 47539986136, four successful original shards |
| Symmetry proofs from 18 earlier donors | 15 | Run 47585481898, archived Lean source and accepted theorem names |
| Later direct policy packets | 76 | Original signed-mass emitter and an immutable, completed policy tree for each cell |
| Conic chart proofs | 13 | Per-root signed matrices, all generated charts, and byte-bound donor imports |
| Chart proofs on a proper subcell | 4 | Four complete policy trees with exact conic substitutions |
| Stored direct split proof | 1 | Root552.lean, proved from cells 586, 591, and 592 |

The last 94 cells expand to 350 module occurrences. Four conic proofs share 14 files for subcells of root 629. All 42 repeat occurrences have identical bytes. The resulting 308 distinct files import 293 distinct earlier root modules and three shared abstractions. Across the entire assembly there are 1,205 root and helper files plus eight core files. The import graph has a topological order in `modules.json`. A separate literal-endpoint check read the exact array named in each exported theorem. All 9,910 packed endpoint vectors agree, in their original order, with the ten vertices assigned to each root by the archived triangulation. The source terms use 741 cell arrays, 221 terminal weight arrays, 15 symmetry arrays, 13 qualified chart arrays, and one private root array. Run `node "$packet/check-vertices.mjs" "$PWD" "$PWD/generated-w160"` after materialization to check these bindings.

Secondary-graph modules such as `H16Root289` do not occur in that order.

## Reproduction

Use a Git checkout of `tharunekam/math-work` containing the commits named in `origins.json`. To add the required histories to a partial checkout, run the following from its root with this directory as the current shell variable `packet`.

```sh
for revision in $(jq -r '.pins[].ref' "$packet/origins.json" | sort -u); do
  git fetch --no-tags origin "$revision"
done
node "$packet/materialize.mjs" "$PWD" "$PWD/generated-w160"
```

The materializer authenticates original source packets by their Git identity and uses the exact historical generator functions. It preserves integer policy weights, checks every complete root's source length, Git identity and SHA-256, and checks the imports of every generated module. The complete replay in `reproduction.json` evaluated the materialization functions on the fetched immutable inputs. It verified 1,213 output files, all root source bytes, all imports, the geometric complement and the namespace of each theorem. This replay ran on V8. The Node command-line wrapper and the Python archive helpers have not yet been executed on a local native host.

## Native evidence and object recovery

At the frozen `da4fa0052f899e61caa22a66db4ddb09a905d41c` snapshot, 952 of the 991 ordinary roots had native acceptance records. Root 152 had timed out at 1,800 seconds in its original 16-root check. Use the later replacement under the same theorem name only after recording its own successful fresh import and source identity. The 15 other cells use the independent geometric lemma; its native check and the final 991-module import were pending when this packet was prepared. This is a ten-class verification of prior sparse-half research.

The first 882 source modules can be reproduced entirely from Git. Their 12 original public job logs supply the 882 actual successful exits and allowed axiom reports in `original-882.json`. The original ZIPs contain the exact generated Lean files, per-module `check.json`, console logs and per-shard catalogues. The individual source hashes of 86 were independently recovered from subsequent original-donor checks and match the regenerated files. The other 796 per-module hash rows have not yet been read out of those ZIPs in this replay. The original compiler wrote .olean files in the separate Formal working tree. The twelve original artifacts archived the sources and object hashes. The 15 symmetry and 36 direct proofs similarly used that original compiler layout.

For all 882 original digest rows, place the unmodified ZIPs in one directory, named by numeric artifact ID. The read-only command `gh api repos/tharunekam/math-work/actions/artifacts/ID/zip` retrieves an original archive. Then run:

```sh
python3 "$packet/audit_original_archives.py" "$zip_directory" "$PWD/generated-w160" "$PWD/original-882-digests.json"
```

The audit compares every original Lean source with the newly materialized bytes, checks the exact appended axiom command, verifies the original native object digest record, and validates all twelve ZIP digests, sizes, CRCs, catalogues and per-root compiler outcomes. The original shared kernel was built with Formal `9097e2f90e66d2f6244209cb1c07f7120d17ec53`, using the workflow at `22cd9340d733b6b78b0b300a0a528494b0d0c885`. The nine locked package revisions and original compiler commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6` are in `origins.json`. The 12 shards and later core sources agree on the weights, graph, and common Lean module identities.

Several later workflows placed their object directories inside the uploaded result. The accepted four-cone and 925 runs collectively rebuilt 90 older donor modules, including 86 of the first 882. Additional accepted runs rebuilt root 552, six newer direct cells, and the seven successful constituents of the first 16-root shard. IDs, ZIP hashes, sizes and expiry observations appear in `artifacts.json`. The published metadata and checker output layout support these cache candidates. To inventory the actual bytes one can run the following command on downloaded, original ZIPs:

```sh
python3 "$packet/scan_objects.py" "$zip_directory" "$PWD/archived-object-inventory.json"
```

The resulting inventory counts only archived modules whose exact source is in this index and whose object bytes pass the authenticated manifest. It records available auxiliary object files and package metadata. A cached object can be used in a final native assembly after the pinned environment imports it successfully. A source-based build can always stage the eight common files in their dependency order, then compile the generated files in the order given in `modules.json`. The final assembly still requires the separately verified geometric router and the aggregator sources.
