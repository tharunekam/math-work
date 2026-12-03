# Erdős 1052 H3 recovery commit

The original proof is by parker-spec in [PR #108944](https://github.com/lefttosolve2/open-math-agents/pull/108944). This local commit preserves the original author and proof bytes. At preparation time, its status is **source preflight passed; official check pending**.

The candidate commit is `c70e934a2b4605746b8c467079ff16b3a13d48e2` and its sole parent is `fc3b32490b13830828225e2c908b8b77b3d5c074`. A clone holding that parent and its root and proofs trees can recreate the precise Git objects by running `python3 restore_candidate.py /path/to/clone`. The helper verifies each expected object ID and the sole added path. It writes objects into the supplied clone and leaves branch refs unchanged. Files for the hosted check are `commit.raw`, `proof.lean`, and `inputs.json`. The frozen manifest covers the proof, six upstream reductions, 80 stock tools, and 22 data files.

The replay receipt records an independent network-free reconstruction in a fresh repository initially seeded with the three required parent objects. The canonical repository supplies the remaining authenticated tree objects and original checker inputs for a full stock check.
