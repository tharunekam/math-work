# Native continuation of seven primary twelve-endpoint forests

The native shards own the disjoint orbit sets {776,777,778}, {779,782}, and {783,784}. Their current assignment is recorded in primary-twelve-native-claims.json.

Each job checks all 61 source digests against primary-twelve-source-d6cac516.json, reads the latest checkpoint files from one observed W50 head, and advances the existing midpoint solver. Each block advances at most 2500 nodes per orbit and stops node advancement after twelve minutes. The starting orbit rotates between blocks. A block preserves both node-conservation identities.

After each block, the publisher compares every remote input digest against the block's recorded input. It creates a Git tree and commit from the latest W50 head, then requests a non-forced fast-forward ref update. Branch movement causes a fresh read and retry. A checkpoint changed by another owner produces an explicit failure, preserving the local output and artifact. The workflow retains the full checker stdout, input head, worker commit, Node version, and cumulative block journal.

The workflow first retires the two superseded queued cover-five runs 48238130819 and 48236841414. Its ARM jobs have a four-hour computation deadline and a 270-minute job limit. Every substantive block is pushed to W50. Final state files and stdout are also uploaded as run artifacts.

The block driver passed two consecutive V8 file-I/O simulations on two distinct orbits, including input-digest continuity and round-robin ordering. Actual Python, Node, workflow, and native-source verification are performed by the hosted jobs.
