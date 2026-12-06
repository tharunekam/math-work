# Primary 1660 native-host census

This census examines the 89 signed native roots listed in `exclusive-reservation.json`, under specimen 323 and the hypothesis `D(1297) = 33`. Their original case IDs lie between 72 and 217. Each is a case in primary 1660. The exact IDs and original native table IDs are paired in the reservation. The ordered pairs have SHA-256 `92fa728df5676566a742b2c7103a31be73bc93d43b56ca4c48dc1e0e06007b65`. Primary 1664 has its own separate workflow.

## Scientific records

Each directory `records/NNN` uses the zero-padded original case index. The root file contains all 36 necessary native domains after signed-line closure, physical plane tests, and pairwise compatibility pruning. Each child file name gives the ordered support and signed row ID at every additional step. For example, `5-1633_21-39.json` first adds support 5 row 1633, then support 21 row 39. A leaf records a physically replayed contradiction, a missing mandatory host, or additional host choices. Only an exhaustively closed tree receives a root result marked `excluded`. The depth-five limit yields `bounded_at_depth` and an explicit frontier when viable descendants remain.

The initial workflow is [run 47618494784](https://github.com/tharunekam/math-work/actions/runs/47618494784). It reads the mathematical source at `ca4744e78ff3302a5bf967b5a00978b4760d025a`. It checks the operation source SHA-256 before execution. A single runner has at most 145 minutes of scientific work and 384 new records per request. Every individual result is published by an ordinary fast-forward Git push and checked on the remote branch. An immutable result with different bytes aborts the run. Holding the request, initial source and exact checkpoint tree fixed makes repeated launches idempotent. The case scheduler advances root and child proofs in small groups so viable siblings receive time. A crash leaves all previously published results available.

## Resumption from the mathematical frontier

Use a fresh checkout of the W102 branch. Check the active workflow first. After a completed request, its run receipt reports the current Git tree of `records/` and which of the 89 roots remain unfinished within this bounded protocol. If the process stopped before the run receipt, the same tree can be read directly from the latest branch.

```sh
git fetch origin research/math-fleet/w102
area=research/lefttosolve/mo-460505/w102/bare-gluing/deeper/positive-323/short-domain/direction-33-native/hosted-native-1660-72
tree=$(git rev-parse "FETCH_HEAD:$area/records")
```

For an unfinished wave, add one new file `requests/resume-<tree>.json` by copying `requests/start-v1.json` and setting `record_tree` to the current 40-character tree ID. The exact case list, science commit and scope digest are fixed. Submit the file on W102 with a subject beginning `[W102 D33 native 1660] `. The runner refuses a stale tree. The same completed frontier gives the same request filename, preventing duplicate work. Each run's immutable summary is in `runs/<run>-<attempt>.json`.

## Cold replay

Use the fixed mathematics checkout above with Node supporting `Uint8Array.fromBase64`, or start Node by loading the same one-line compatibility adapter used by the operator. The class-expansion directory in that checkout is `short-domain/direction-33-native/aperiodic-optional/class-expansion` under `bare-gluing/deeper/positive-323`. For original case `NNN`, copy the saved `root.json` into `fixed-binary-1660/arc-root-NNN.json` in that directory. Run `node verify-native-arc-root.mjs ./fixed-binary-1660/arc-root-NNN.json`. The command `node verify-native-arc-child.mjs /absolute/path/to/the/child.json` then rebuilds the root and every intermediate physical state for that child's complete recorded path. The release checks all original-model signed inputs and the stored geometric and signed fingerprints before accepting the result.
