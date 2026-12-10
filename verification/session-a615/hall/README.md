# Hall and radius-four certificates for Erdős 64

Session sess-20261210-0059-a615. The generic geometry, full extended
checker soundness, original-certificate transport, and strict finite witness
passed Lean 4.33.1 in [run 48452573768](https://github.com/tharunekam/math-work/actions/runs/48452573768).
The four exact compiler records are under checked/. Each includes the source,
object and stdout hashes, exact command, dependencies, version, and axiom list.
The complete stdout files are preserved beside them. All ten printed
declarations use only propext, Classical.choice, and Quot.sound.

These are helper conclusions. They do not on their own classify all masks.

## Geometry and checker

The underlying W878 partial-Hall argument uses the incidence-tree normalization
adapted from Sean McLellan (Oceanswave). A point has six first neighbors in the
same-side point graph. For every subset T of already exposed neighbors, the
four fresh second-generation points required by each member of T are pairwise
disjoint. Thus their candidate fronts must cover at least 4|T| points. Taking
the full first layer gives 24 fresh points, hence at least 31 points in the
closed radius-four overgraph ball. Dual statements use transposition.

ClassifierHallGeometry proves these facts, including bitwise overestimates.
ClassifierHall proves that packed upper rows contain every possible completion
edge. The executable tests materialize 35 upper-row masks and test nonzero
bitwise intersections. Extra high bits can only enlarge these predicates.
The subset selector filters List.finRange 35 in ascending order before zipIdx;
a direct subset check remains part of the independently verified predicate.

ClassifierCertificateBridge embeds original Cert/check proofs and transports
the mask-seed interface. ClassifierHallExample checks the strict mask4397
witness from W878: the subset {10,28} of {5,10,28,31} has only seven possible
second-generation points rather than eight; all 70 radius and 1,197 previously
available full-layer Hall checks had passed in the independent set/BFS replay.

## Search and packet diagnostics

Use patch_search.py on the experimental W878 sym_search.cpp at Git blob
4e530b65bfdc4de5aced0f8caf78fe4ca8c9e857, not the older source inside the
original program capsule. Optionally apply patch_degree_first.py next, only
in extras hall mode. It tests cheap degree failures before geometric tests.
On mask4732 this reduces expensive geometric leaves from 3,869 to 1,261
without changing the 10,581-node search tree. On mask4396 all 11,317 leaves
are degree contradictions. The numerical and packet round-trip measurements
are preserved in degree-first-and-packet-replay.json.

The full original-order benchmark in
[run 48451087569](https://github.com/tharunekam/math-work/actions/runs/48451087569)
records all five complete searches in complete-benchmark.json. Mask4680 drops
from 70,478,523 to 41,987,605 nodes while retaining 588 models. Mask4681 drops
from 8,023,215 to 3,943,315, with no models. These are search diagnostics,
not a substitute for independent kernel checking.

The raw little-endian u16 wire uses 0..69 for degree failures, 70..11094 for
binary and orbit splits, 28500..28569 for radius failures, 30000 + 64 times
(35 times side plus root) plus the six-bit subset for Hall failures, and
65535 for raw model leaves. pack_hall.py maps models into 45056..49151
before introducing references starting at 49152. This avoids overlap with
Hall tokens above 32767. ClassifierHallPacked.lean decodes into HallCert;
each resulting tree still has to pass checkFromHall. The independent byte
replay reproduced the original transcripts for 4732, 4970, 4396, and 4397 at
both 127 and 511 maximum words per shard.

## Pinned inputs

The verifier uses formal-conjectures 9097e2f90e66d2f6244209cb1c07f7120d17ec53,
Mathlib 0df444a360eaa60ab8c11dca51a86af692955474, and Lean 4.33.1. It
validates all dependency source and object hashes against the pinned
program capsule. The helper gate watches only the relevant source and
verification files. Benchmarking is opt-in; receipt updates do not retrigger it.
